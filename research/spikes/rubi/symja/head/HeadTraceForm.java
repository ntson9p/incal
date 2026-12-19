// SPDX-License-Identifier: AGPL-3.0-or-later
// Spike helper: evaluates each argument with Symja's relaxed ExprEvaluator and prints the result.
// Used against an unreleased Symja master build (3.3.0-SNAPSHOT, commit b4e0fe34) to show
// TraceForm's step output, e.g.
//   java -cp "symja-head-jars/*:." HeadTraceForm 'TraceForm(Integrate(Sin(x)^5,x),Infinity)'
// Not compiled by pom.xml (that build pins the 3.2.0 release).
import org.matheclipse.core.eval.ExprEvaluator;
import org.matheclipse.core.interfaces.IExpr;

public class HeadTraceForm {
  public static void main(String[] args) {
    ExprEvaluator util = new ExprEvaluator();
    for (String s : args) {
      long t = System.nanoTime();
      IExpr r = util.eval(s);
      System.out.println("=== " + s + "   [" + (System.nanoTime() - t) / 1000000 + " ms]\n" + r);
    }
    System.exit(0);
  }
}
