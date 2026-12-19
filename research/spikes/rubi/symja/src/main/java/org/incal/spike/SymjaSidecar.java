// SPDX-License-Identifier: AGPL-3.0-or-later
// Rubi provider spike (research only): a Symja sidecar for incal.
package org.incal.spike;

import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;

import org.matheclipse.core.basic.Config;
import org.matheclipse.core.eval.EvalEngine;
import org.matheclipse.core.expression.F;
import org.matheclipse.core.expression.S;
import org.matheclipse.core.form.output.OutputFormFactory;
import org.matheclipse.core.interfaces.AbstractEvalStepListener;
import org.matheclipse.core.interfaces.IAST;
import org.matheclipse.core.interfaces.IExpr;
import org.matheclipse.core.interfaces.ISymbol;
import org.matheclipse.core.patternmatching.IPatternMatcher;
import org.matheclipse.core.patternmatching.RulesData;

/**
 * A line-oriented Symja sidecar.
 *
 * <p>Request (one line, tab separated): {@code CMD <tab> id <tab> integrand <tab> variable}, where
 * CMD is {@code INT} (antiderivative) or {@code TRACE} (antiderivative plus the Rubi rule
 * applications) and integrand/variable are Mathematica InputForm text. The integrand is parsed by
 * Symja's Mathematica-syntax parser and only ever passed to {@code Integrate}.
 *
 * <p>Response: a block of lines
 *
 * <pre>
 * &lt;&lt;&lt;BEGIN id
 * status=ok|unevaluated|timeout|error
 * millis=123
 * result=&lt;InputForm, one line&gt;        (ok / unevaluated)
 * detail=&lt;text&gt;                        (error)
 * step=&lt;depth&gt;\t&lt;rule&gt;\t&lt;integral&gt;\t&lt;rhs&gt;\t&lt;result&gt;   (TRACE, one per rule)
 * END&gt;&gt;&gt; id
 * </pre>
 *
 * <p>Each request runs in a fresh {@link EvalEngine} on a worker thread with a large stack. After
 * the time limit the worker is interrupted (Symja checks the interrupt flag cooperatively); if it
 * does not stop within a grace period the sidecar reports {@code timeout}, prints {@code
 * @@RESTART} and exits so the parent starts a fresh JVM.
 */
public final class SymjaSidecar {

  private static final long STACK_BYTES = 64L << 20;
  private static final long GRACE_MILLIS = 10000;
  private static final double WALL_FACTOR = 8.0;

  private static final PrintStream OUT =
      new PrintStream(new java.io.FileOutputStream(java.io.FileDescriptor.out), true,
          StandardCharsets.UTF_8);

  /** The rule LHS object of every Integrate pattern rule, mapped to its Rubi rule number. */
  private static Map<IExpr, Integer> RULE_NUMBERS; // non-null once the rule list is wrapped

  private SymjaSidecar() {}

  public static void main(String[] args) throws Exception {
    double seconds = args.length > 0 ? Double.parseDouble(args[0]) : 8.0;
    long t0 = System.nanoTime();
    // keep Symja's own chatter (System.out) away from the protocol stream
    System.setOut(new PrintStream(System.err, true, StandardCharsets.UTF_8));
    Config.FILESYSTEM_ENABLED = false;
    F.initSymja();
    Outcome warm = run("INT", "Sin[x]^2*Cos[x]^3", "x", 120.0);
    long ready = (System.nanoTime() - t0) / 1_000_000;
    long processCpu = ((com.sun.management.OperatingSystemMXBean) java.lang.management
        .ManagementFactory.getOperatingSystemMXBean()).getProcessCpuTime() / 1_000_000;
    OUT.println("@@READY millis=" + ready + " process_cpu_millis=" + processCpu + " warmup=" + warm.status + " symja=" + symjaVersion());

    BufferedReader in =
        new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    String line;
    while ((line = in.readLine()) != null) {
      if (line.isBlank()) {
        continue;
      }
      String[] f = line.split("\t", -1);
      if (f.length != 4) {
        OUT.println("<<<BEGIN ?\nstatus=error\ndetail=bad request\nEND>>> ?");
        continue;
      }
      Outcome o = run(f[0], f[2], f[3], seconds);
      StringBuilder b = new StringBuilder();
      b.append("<<<BEGIN ").append(f[1]).append('\n');
      b.append("status=").append(o.status).append('\n');
      b.append("millis=").append(o.millis).append('\n');
      b.append("cpu_millis=").append(o.cpuMillis).append('\n');
      if (o.result != null) {
        b.append("result=").append(oneLine(o.result)).append('\n');
      }
      if (o.detail != null) {
        b.append("detail=").append(oneLine(o.detail)).append('\n');
      }
      for (String s : o.steps) {
        b.append("step=").append(oneLine(s)).append('\n');
      }
      b.append("END>>> ").append(f[1]);
      OUT.println(b);
      if (o.stuck) {
        OUT.println("@@RESTART");
        OUT.flush();
        System.exit(3);
      }
    }
    OUT.flush();
    System.exit(0);
  }

  /** matheclipse-core's Maven version, from the pom.properties packed in its jar. */
  private static String symjaVersion() {
    try (java.io.InputStream in = Config.class.getResourceAsStream(
        "/META-INF/maven/org.matheclipse/matheclipse-core/pom.properties")) {
      java.util.Properties p = new java.util.Properties();
      if (in != null) {
        p.load(in);
      }
      return p.getProperty("version", "unknown");
    } catch (java.io.IOException e) {
      return "unknown";
    }
  }

  private static String oneLine(String s) {
    return s.replace('\n', ' ').replace('\r', ' ');
  }

  static final class Outcome {
    String status = "error";
    String result;
    String detail;
    long millis;
    long cpuMillis;
    boolean stuck;
    List<String> steps = new ArrayList<>();
  }

  private static Outcome run(String cmd, String integrand, String var, double seconds) {
    Outcome o = new Outcome();
    boolean trace = cmd.equals("TRACE");
    AtomicReference<Throwable> failure = new AtomicReference<>();
    java.util.concurrent.atomic.AtomicLong cpuNs = new java.util.concurrent.atomic.AtomicLong();
    CountDownLatch done = new CountDownLatch(1);
    long t0 = System.nanoTime();
    Thread worker = new Thread(null, () -> {
      try {
        // Parse with the Mathematica-syntax (case-sensitive) parser, then evaluate in a
        // relaxed-syntax engine. Symja 3.2.0 registers its built-ins in the relaxed (lower-case)
        // symbol table only: a strict parse turns Sin, Sqrt, Log, ... into plain user symbols,
        // and Rubi silently leaves such integrals unevaluated. So: symbols in head position are
        // looked up again by the relaxed parser (Sin -> the built-in Sin), and symbols in leaf
        // position (the problem's variables and parameters) are renamed to fresh lower-case
        // names (relaxed syntax folds case: A = a, and e would be read as E), and renamed back
        // for the output.
        EvalEngine strict = new EvalEngine(false);
        EvalEngine.set(strict);
        IExpr f0 = strict.parse(integrand);
        IExpr x0 = strict.parse(var);
        if (f0 == null || x0 == null || !x0.isSymbol() || x0.isBuiltInSymbol()) {
          o.status = "error";
          o.detail = "unreadable request";
          return;
        }
        List<IExpr> leaves = new ArrayList<>();
        List<IExpr> heads = new ArrayList<>();
        collectUserSymbols(x0, leaves, heads, false);
        collectUserSymbols(f0, leaves, heads, false);
        EvalEngine engine = new EvalEngine(true);
        EvalEngine.set(engine);
        engine.setQuietMode(true);
        Map<IExpr, IExpr> fwd = new IdentityHashMap<>();
        Map<IExpr, IExpr> back = new java.util.HashMap<>();
        for (int k = 0; k < leaves.size(); k++) {
          IExpr t = engine.parse(safeName(((ISymbol) leaves.get(k)).getSymbolName()));
          fwd.put(leaves.get(k), t);
          back.put(t, leaves.get(k));
        }
        for (IExpr h : heads) {
          if (fwd.containsKey(h)) {
            o.status = "error";
            o.detail = "symbol used as a function and a variable: " + h;
            return;
          }
          fwd.put(h, engine.parse(((ISymbol) h).getSymbolName()));
        }
        IExpr f = F.subst(f0, e -> fwd.getOrDefault(e, F.NIL));
        IExpr x = fwd.get(x0);
        Listener listener = null;
        if (trace) {
          ruleNumbers();
          setTraceRewriteRule(true);
          listener = new Listener();
          engine.setStepListener(listener);
        }
        IExpr r;
        try {
          r = engine.evaluate(F.Integrate(f, x));
        } finally {
          if (trace) {
            engine.setTraceMode(false);
            setTraceRewriteRule(false);
          }
        }
        IExpr out = F.subst(r, e -> back.getOrDefault(e, F.NIL));
        o.result = inputForm(out);
        o.status = r.has(S.Integrate) ? "unevaluated" : "ok";
        o.detail = "heads=" + heads + " leaves=" + leaves;
        if (listener != null) {
          o.steps.addAll(listener.render(e -> F.subst(e, u -> back.getOrDefault(u, F.NIL))));
        }
      } catch (Throwable t) {
        failure.set(t);
      } finally {
        cpuNs.set(java.lang.management.ManagementFactory.getThreadMXBean()
            .getCurrentThreadCpuTime());
        EvalEngine.remove();
        done.countDown();
      }
    }, "symja-worker", STACK_BYTES);
    worker.setDaemon(true);
    worker.start();
    // The limit is CPU time of the worker thread, not wall time: the benchmark machine is shared,
    // and wall time would charge Symja for other processes. WALL_FACTOR bounds the wall time.
    java.lang.management.ThreadMXBean mx = java.lang.management.ManagementFactory.getThreadMXBean();
    long limitNs = (long) (seconds * 1e9);
    long wallCapNs = (long) (WALL_FACTOR * seconds * 1e9);
    try {
      while (!done.await(20, TimeUnit.MILLISECONDS)) {
        long cpu = mx.getThreadCpuTime(worker.getId());
        long wall = System.nanoTime() - t0;
        if (cpu > limitNs || wall > wallCapNs) {
          worker.interrupt();
          Outcome t = new Outcome();
          t.status = "timeout";
          t.detail = cpu > limitNs ? "cpu" : "wall";
          t.cpuMillis = cpu / 1_000_000;
          if (!done.await(GRACE_MILLIS, TimeUnit.MILLISECONDS)) {
            t.stuck = true;
          }
          t.millis = (System.nanoTime() - t0) / 1_000_000;
          return t;
        }
      }
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
    }
    o.millis = (System.nanoTime() - t0) / 1_000_000;
    o.cpuMillis = cpuNs.get() / 1_000_000;
    Throwable t = failure.get();
    if (t != null) {
      o.status = "error";
      o.result = null;
      o.detail = t.getClass().getSimpleName() + ": " + t.getMessage();
    }
    return o;
  }

  /**
   * A lower-case name for a user symbol that keeps Mathematica's canonical order (a < A < b < B,
   * so Plus/Times terms come out in the order Rubi was written for) and keeps names that differ
   * only in case apart: a -> zzaq0, A -> zzaq1, mm -> zzmmq00.
   */
  static String safeName(String name) {
    StringBuilder mask = new StringBuilder();
    for (char c : name.toCharArray()) {
      mask.append(Character.isUpperCase(c) ? '1' : '0');
    }
    return "zz" + name.toLowerCase(java.util.Locale.ROOT) + "q" + mask;
  }

  /** User (non built-in) symbols in order of first appearance, each once, by position. */
  private static void collectUserSymbols(IExpr e, List<IExpr> leaves, List<IExpr> heads,
      boolean head) {
    if (e.isSymbol()) {
      List<IExpr> out = head ? heads : leaves;
      if (!e.isBuiltInSymbol() && out.stream().noneMatch(u -> u == e)) {
        out.add(e);
      }
      return;
    }
    if (e.isAST()) {
      IAST a = (IAST) e;
      collectUserSymbols(a.head(), leaves, heads, true);
      for (int i = 1; i < a.size(); i++) {
        collectUserSymbols(a.get(i), leaves, heads, false);
      }
    }
  }

  static final boolean DEBUG = Boolean.getBoolean("sidecar.debug");

  static String shorten(IExpr e) {
    String t = String.valueOf(e);
    return t.length() > 160 ? t.substring(0, 160) + "..." : t;
  }

  private static String inputForm(IExpr e) {
    StringBuilder buf = new StringBuilder();
    OutputFormFactory off = OutputFormFactory.get(false, false);
    off.setIgnoreNewLine(true);
    off.setInputForm(true);
    off.convert(buf, e);
    return buf.toString();
  }

  /**
   * {@code Config.TRACE_REWRITE_RULE} (Symja 3.2.0) switches the rewrite-rule trace on; later
   * snapshots replaced it, so it is set by reflection and the sidecar compiles against both.
   */
  private static void setTraceRewriteRule(boolean on) throws Exception {
    try {
      Config.class.getField("TRACE_REWRITE_RULE").setBoolean(null, on);
    } catch (NoSuchFieldException e) {
      if (on) {
        throw new UnsupportedOperationException("TRACE needs Symja 3.2.0's rewrite-rule trace");
      }
    }
  }

  /** The Integrate rule the innermost rule loop is trying now (its Rubi rule number). */
  static final ThreadLocal<IPatternMatcher> CURRENT_RULE = new ThreadLocal<>();

  /**
   * Symja 3.2.0's trace says which integral a rule rewrote and into what, but not which rule. The
   * rule loop of {@code RulesData.evalDownRule} iterates the private list of Integrate rules; this
   * wraps that list (reflection, once) so that its iterator records the rule it hands out. A rule
   * reports its rewrite right after its left-hand side matched, before anything else is evaluated,
   * so at that moment the recorded rule is the one that fired.
   */
  @SuppressWarnings("unchecked")
  private static synchronized void ruleNumbers() throws Exception {
    if (RULE_NUMBERS == null) {
      RulesData data = S.Integrate.getRulesData();
      Field field = RulesData.class.getDeclaredField("fPatternDownRules");
      field.setAccessible(true);
      List<IPatternMatcher> rules = (List<IPatternMatcher>) field.get(data);
      field.set(data, new TrackingList(rules));
      RULE_NUMBERS = new IdentityHashMap<>();
      if (DEBUG) {
        System.err.println("RULES " + rules.size());
      }
    }
  }

  static final class TrackingList extends ArrayList<IPatternMatcher> {
    private static final long serialVersionUID = 1L;

    TrackingList(List<IPatternMatcher> rules) {
      super(rules);
    }

    @Override
    public java.util.Iterator<IPatternMatcher> iterator() {
      java.util.Iterator<IPatternMatcher> it = super.iterator();
      return new java.util.Iterator<IPatternMatcher>() {
        @Override
        public boolean hasNext() {
          return it.hasNext();
        }

        @Override
        public IPatternMatcher next() {
          IPatternMatcher pm = it.next();
          CURRENT_RULE.set(pm);
          return pm;
        }
      };
    }
  }

  /**
   * Records the Rubi rule applications from Symja's rewrite-rule trace
   * ({@code Config.TRACE_REWRITE_RULE}). {@code PatternMatcherAndEvaluator} brackets every rule
   * whose left-hand side matched with {@code setUp(lhs)} / {@code tearDown(lhs)} and reports
   * {@code add(integral, instantiated RHS, {Integrate, "RewriteRule"})}; the evaluated result is
   * appended to that hint list only if the rule's condition held. Applications nest by the
   * setUp/tearDown brackets.
   */
  static final class Listener extends AbstractEvalStepListener {
    static final class Entry {
      int level;
      int rule;
      IExpr integral;
      IExpr rhs;
      IAST hints;
    }

    private final List<Entry[]> stack = new ArrayList<>();
    private final List<Entry> entries = new ArrayList<>();

    @Override
    public void setUp(IExpr expr, int recursionDepth, Object stackMarker) {
      stack.add(new Entry[1]);
    }

    @Override
    public void tearDown(IExpr result, int recursionDepth, boolean commitTraceFrame,
        Object stackMarker) {
      if (!stack.isEmpty()) {
        stack.remove(stack.size() - 1);
      }
    }

    @Override
    public void add(IExpr inputExpr, IExpr resultExpr, int recursionDepth, long iterationCounter,
        IAST hints) {
      if (hints == null || hints.argSize() < 2 || hints.arg1() != S.Integrate
          || !hints.arg2().toString().equals("RewriteRule") || stack.isEmpty()) {
        return;
      }
      Entry e = new Entry();
      for (Entry[] frame : stack) {
        if (frame[0] != null && frame[0].hints.argSize() < 3) {
          e.level++; // an enclosing rewrite whose result is still being evaluated
        }
      }
      IPatternMatcher pm = CURRENT_RULE.get();
      e.rule = pm == null ? -1 : pm.getLHSPriority();
      e.integral = inputExpr;
      e.rhs = resultExpr;
      e.hints = hints;
      stack.get(stack.size() - 1)[0] = e;
      entries.add(e);
    }

    /** One line per rule that fired: level, rule, integral, instantiated RHS, result. */
    List<String> render(java.util.function.Function<IExpr, IExpr> back) {
      List<String> out = new ArrayList<>();
      for (Entry e : entries) {
        if (e.hints.argSize() < 3) {
          continue; // the condition failed: the rule did not fire
        }
        IExpr result = e.hints.get(e.hints.argSize());
        out.add(e.level + "\t" + e.rule + "\t" + inputForm(back.apply(e.integral)) + "\t"
            + inputForm(back.apply(e.rhs)) + "\t" + inputForm(back.apply(result)));
      }
      return out;
    }
  }
}
