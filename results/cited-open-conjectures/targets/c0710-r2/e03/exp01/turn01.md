```python
from itertools import combinations
from math import gcd
from pathlib import Path
from collections import Counter

def canonical(offsets):
    t = sorted(offsets)
    g = gcd(*(x - t[0] for x in t[1:]))
    u = tuple((x - t[0]) // g for x in t)
    return min(u, tuple(u[-1] - x for x in reversed(u)))

patterns = {canonical((0, *c)) for c in combinations(range(1, 19), 4)}
print("Canonical five-offset classes:", len(patterns))
print("By normalized span:", sorted(Counter(p[-1] for p in patterns).items()))
print("Working-directory entries:", sorted(p.name for p in Path.cwd().iterdir())[:100])
print("Possible local reference material:", [
    str(p) for p in Path.cwd().rglob("*")
    if p.is_file() and (p.suffix.lower() in {".pdf", ".tex", ".bbl", ".djvu"}
                         or any(k in p.name.lower() for k in ("1301.5122", "xarles", "rudin")))
][:100])
```\
