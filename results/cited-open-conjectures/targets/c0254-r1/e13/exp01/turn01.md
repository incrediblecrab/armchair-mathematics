```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from itertools import product

print("Workspace:", sorted(p.name for p in Path.cwd().iterdir())[:100])
print("Programs:", {s: which(s) for s in (
    "nauty-geng", "geng", "nauty-labelg", "labelg", "genreg", "snarkhunter",
    "g++", "clang++", "gcc", "pkg-config")})
print("Modules:", {s: bool(find_spec(s)) for s in (
    "pynauty", "igraph", "sage", "networkx", "pysat", "numba")})

# 0 is the cap port; subdivide edge 1--2 of K4 on 1,2,3,4.
edges = [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
for midpoint in (0,1):
    states = []
    for c in product(range(2), repeat=5):
        mono = [int(c[0] == midpoint), 0, 0, 0, 0]
        for u,v in edges:
            if c[u] == c[v]:
                mono[u] += 1
                mono[v] += 1
        if max(mono) <= 1:
            states.append((c[0], 2*sum(c)-5, "".join(map(str,c))))
            assert c[1] == c[2] != c[0] and sum(c[1:]) == 2
    print("Midpoint", midpoint, "cap (port, weight, mask in vertex order):", states)
```
