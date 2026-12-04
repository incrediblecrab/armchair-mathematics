```python
from pathlib import Path
from itertools import pairwise
from math import comb
import os

# Look for the published seed offline, within the task directory only.
root = Path.cwd()
hits = []
if root not in (Path(root.anchor), Path.home()):
    for base, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"__pycache__", "node_modules", "site-packages", "venv"}]
        for name in files:
            p = (Path(base) / name).relative_to(root)
            s = str(p).lower()
            if (any(t in s for t in ("palt", "cmon", "table8", "table_8",
                                      "table-8", "ram-num", "parsed_graph", "supplement"))
                or name.lower().endswith((".g6", ".graph6", ".zip", ".tar.gz", ".tgz"))
                or (len(p.parts) == 1 and not name.startswith("."))):
                hits.append(str(p))
print("Potential local inputs:", len(hits))
for p in sorted(hits, key=lambda s: (not ("palt" in s and "cmon" in s),
                                      not ("26" in s), s))[:100]:
    print(p)

# Exact rank-only checks before substituting the seed colors.
fwd = (0, 5, 1, 4, 2, 3)
patterns = (fwd, tuple(5-i for i in fwd), (0, 1, 2, 3, 4, 5, 0))
total = mixed = 0
for k in range(7):
    n = comb(13, k) * comb(14, 6-k)
    cross = tuple(sum((i < k) != (j < k) for i, j in pairwise(p)) for p in patterns)
    print("left ranks, six-subsets, crossing edges (F,R,C):", k, n, cross)
    total += n
    if 0 < k < 6:
        assert cross[2] == 2
        mixed += n
assert total == comb(27, 6) == 296010
print("mixed subsets:", mixed, "internal:", total-mixed, "interface variables:", 13*14)
```
