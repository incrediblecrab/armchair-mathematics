```python
from fractions import Fraction
from math import lcm
import numpy as np

side = 16
N = 1 << side
mu = 2  # Bit k-1 records a part of length k; mask 2 is (2,).

def parts(mask):
    return tuple(k for k in range(mask.bit_length(), 0, -1)
                 if mask & (1 << (k - 1)))

size = [0] * N
groups = {}
targets = {w: [] for w in range(13, 17)}
for m in range(1, N):
    lam = parts(m)
    size[m] = sum(lam)
    corners = 0
    for r, k in enumerate(lam):
        if r + 1 < len(lam) and lam[r + 1] == k - 1:
            continue
        corners += 1
        pred = m - (1 if k == 1 else 1 << (k - 2))
        src, dst = groups.setdefault((r, r + k - 1), ([], []))
        src.append(pred)
        dst.append(m)
    if lam[0] in targets and len(lam) >= 5 and corners >= 3:
        targets[lam[0]].append(m)

# Every interval has exactly one saturated chain adding its cells in row-major order.
edges = [(np.array(src, dtype=np.intp), np.array(dst, dtype=np.intp))
         for _, (src, dst) in sorted(groups.items())]
assert sum(len(src) for src, dst in edges) == (side + 1) * (1 << (side - 2))
del groups

def proper_step(c):
    z = c.copy()
    for src, dst in edges:
        z[dst] += z[src]
    return z - c

deg = side * (side + 1) // 2 - 2
D = lcm(*range(1, deg + 1))
c = np.zeros(N, dtype=object)
c[mu] = 1
scaled = np.zeros(N, dtype=object)
for j in range(1, deg + 1):
    c = proper_step(c)
    if j == 1:
        assert c[:3].tolist() == [0, 0, 0] and all(c[3:] == 1)
    if j == 2:
        c2 = c.copy()
    if j == 3:
        c3 = c.copy()
    scaled += ((1 if j % 2 else -1) * (D // j)) * c
assert c[-1] > 0 and not any(c[:-1]) and not any(proper_step(c))

for w, masks in targets.items():
    ranked = sorted(masks, key=scaled.__getitem__)
    m = ranked[0]
    v = scaled[m]
    second = next((scaled[a] for a in ranked if scaled[a] != v), None)
    print("width", w, "tested", len(masks),
          "negative", sum(scaled[a] < 0 for a in masks),
          "zero", sum(scaled[a] == 0 for a in masks),
          "minimum", Fraction(v, D), "minimizers", sum(scaled[a] == v for a in masks),
          "lambda", parts(m), "next_distinct_gap",
          Fraction(second - v, D) if second is not None else None)

m = min((m for masks in targets.values() for m in masks), key=scaled.__getitem__)
print("global lambda", parts(m), "mu (2,)", "degree", size[m] - 2,
      "slope", Fraction(scaled[m], D),
      "Omega(0..3)", [0, 1, 2 + c2[m], 3 + 3*c2[m] + c3[m]])
```
