```python
from pathlib import Path
import os
import sympy as sp

# Check the period of the map itself, not just of the integer labeling.
# The subtraction-free exchange x'_k = (1 + product of neighbors)/x_k
# tropicalizes to (2.2) with empty Gamma.
def star_round(state):
    center, *leaves = state
    c = sp.cancel((1 + sp.prod(leaves)) / center)
    return (c, *(sp.cancel((1 + c) / leaf) for leaf in leaves))

for n, period in ((2, 5), (3, 6)):
    seed = sp.symbols(f"x0:{n}")
    state = seed
    returns = []
    for r in range(1, period + 1):
        state = star_round(state)
        if all(sp.cancel(a - b) == 0 for a, b in zip(state, seed)):
            returns.append(r)
    print(f"A{n} symbolic labeled-seed return rounds:", returns)
    assert returns == [period]

# Look for a nested or generically named local paper missed by the first
# filename check. Stay inside the task directory; do not follow symlinks.
root = Path.cwd()
if root not in (Path(root.anchor), Path.home()):
    candidates = []
    for base, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"node_modules", "__pycache__", "venv", "site-packages"}]
        for name in names:
            p = Path(base, name)
            if p.is_symlink():
                continue
            if (p.suffix.lower() in {".pdf", ".tex", ".txt", ".md"} or
                any(s in name.lower() for s in ("2510.18031", "zamolod", "chin", "hand-check"))):
                candidates.append(str(p.relative_to(root)))
    print("Local document candidates:", sorted(candidates)[:60])
```
