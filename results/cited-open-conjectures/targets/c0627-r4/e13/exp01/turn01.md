```python
from itertools import product
from importlib.util import find_spec
from shutil import which

print("Available:", {p: bool(find_spec(p)) for p in ("pynauty", "igraph", "numba")})
print("Executables:", {p: which(p) for p in ("g++", "clang++", "labelg")})

# Encode (x0,x1,x2,x3) as x0 + 3*x1 + 9*x2 + 27*x3.
V = range(81)
digits = [tuple(x // 3**j % 3 for j in range(4)) for x in V]
add = [[sum((a+b) % 3 * 3**j for j, (a,b) in enumerate(zip(digits[x], digits[y])))
        for y in V] for x in V]

for W in (10, 11, 12):
    tokens = [0, 1, 3, 9, 27] * 2 + [4] * (W-10)
    layers = [{0}] + [set() for _ in range(12)]
    for x in tokens:
        for j in range(12, 0, -1):
            layers[j].update(add[x][a] for a in layers[j-1])
    assert 0 not in layers[3] and 0 not in layers[12]
    F = [set().union(*(layers[t-m] for t in (3,12) if t >= m)) for m in range(13)]
    for last in (2, 3):
        masses = [2] * (3 if W == 12 else 4) + [last]
        # Initial certificate search: restrict equal-mass blocks to equal assignments.
        types = sorted(set(masses))
        for vals in product(V, repeat=len(types)):
            ys = [vals[types.index(m)] for m in masses]
            sums = [(0, 0)]
            for m, y in zip(masses, ys):
                new = [(n+m, add[s][y]) for n,s in sums]
                if any(s in F[n] for n,s in new):
                    break
                sums += new
            else:
                print("Filter survivor:", W, "tokens", tokens, "masses", masses,
                      "negative sums", ys, "subset checks", sorted(set(sums[1:])))
                break
        else:
            print("No constant-per-mass survivor for this sample:", W, masses)
```
