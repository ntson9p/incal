/* incal.report: render the math of a review report with the inlined KaTeX.
 *
 * - Elements with class "tex" hold one LaTeX expression as text; they are
 *   rendered from textContent (never innerHTML). Class "display" selects
 *   display mode.
 * - Elements with class "prose" hold localized text with inline math between
 *   \( and \); auto-render handles those, with no other delimiters.
 * - Only \htmlClass is trusted, and only for the highlight classes hl-N.
 * Without JavaScript the LaTeX source stays visible as plain text.
 */
(function () {
  "use strict";
  var katex = window.katex;
  if (!katex) {
    return;
  }
  var base = {
    throwOnError: false,
    strict: "ignore",
    trust: function (ctx) {
      return ctx.command === "\\htmlClass" && /^hl-[0-9]+$/.test(String(ctx["class"]));
    }
  };
  function withOptions(extra) {
    var out = {};
    var key;
    for (key in base) {
      out[key] = base[key];
    }
    for (key in extra) {
      out[key] = extra[key];
    }
    return out;
  }
  var i;
  var nodes = document.querySelectorAll(".tex");
  for (i = 0; i < nodes.length; i++) {
    var el = nodes[i];
    try {
      katex.render(el.textContent, el, withOptions({ displayMode: el.classList.contains("display") }));
      el.classList.add("rendered");
    } catch (err) {
      el.classList.add("tex-unrendered");
    }
  }
  var autoRender = window.renderMathInElement;
  if (typeof autoRender !== "function") {
    return;
  }
  var inline = withOptions({ delimiters: [{ left: "\\(", right: "\\)", display: false }] });
  nodes = document.querySelectorAll(".prose");
  for (i = 0; i < nodes.length; i++) {
    autoRender(nodes[i], inline);
  }
})();
