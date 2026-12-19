# incal engine

The `incal` Python library: LaTeX in, verified answer and human-style steps
out, with no LLM at runtime. See the [project README](../README.md) and the
[design documents](../docs/README.md).

```bash
uv venv .venv && uv pip install -p .venv -e ".[dev]"
.venv/bin/incal solve '\frac{d}{dx}\left(3x^2+5x-7\right)'
.venv/bin/pytest
```
