```python
from fractions import Fraction
from math import comb, factorial
import numpy as np

# Recheck the minimum using strict partition row lengths and proper chains,
# without the rank symmetry, its roots, or interpolation.
lam = (21, 18, 17, 14, 13, 11, 9, 7, 5, 3, 1)
mu = (14, 12, 11, 8, 7, 4, 2, 0, 0, 0, 0)
d = sum(lam) - sum(mu)
r = len(lam)
assert d == 61 and max(a-b for a, b in zip(lam, mu)) < 8

def partitions(i, previous, code):
    if i == r:
        yield code
        return
    cap = min(lam[i], max(previous-1, 0))
    for a in range(mu[i], cap+1):
        yield from partitions(i+1, a, 8*code + a-mu[i])

keys = np.fromiter(partitions(0, lam[0]+1, 0), dtype=np.int64)
assert len(keys) == 415660 and np.all(keys[:-1] < keys[1:])
edges = []
for i in range(r):
    unit = 8**(r-1-i)
    row = (keys//unit) % 8 + mu[i]
    below = (keys//(unit//8)) % 8 + mu[i+1] if i+1 < r else 0
    removable = (below == 0) | (row > below+1)
    for a in range(mu[i]+1, lam[i]+1):
        dst = np.flatnonzero((row == a) & removable)
        parent = keys[dst] - unit
        src = keys.searchsorted(parent)
        assert np.array_equal(keys[src], parent)
        edges.append((src.astype(np.int32), dst.astype(np.int32)))

# For each nested pair there is exactly one path adding the difference
# top row first, and within each row from left to right.
v = np.zeros(len(keys), dtype=object)
v[0] = 1
C = [0]
for j in range(1, d+1):
    old = v.copy()
    for src, dst in edges:
        v[dst] += v[src]
    v -= old
    C.append(int(v[-1]))

slope = sum(Fraction((-1)**(j-1)*C[j], j) for j in range(1, d+1))
assert slope == Fraction(1600421, 6183948445675)

# Omega(t) = sum C[j] binom(t,j). Recover all power coefficients scaled by d!.
scale = factorial(d)
p, falling = [0]*(d+1), [1]
for j in range(1, d+1):
    falling = [a-(j-1)*b for a, b in zip([0]+falling, falling+[0])]
    multiplier = C[j]*(scale//factorial(j))
    for q, a in enumerate(falling):
        p[q] += multiplier*a
assert p[0] == 0 and min(p[1:]) > 0 and Fraction(p[1], scale) == slope
counts = [sum(comb(k,j)*C[j] for j in range(k+1)) for k in range(5)]
print("area", d, "interval size", len(keys), "Omega(0..4)", counts)
print("C_1..C_4", C[1:5], "C_d", C[-1])
print("proper-chain slope", slope, "positive nonconstant coefficients", sum(a > 0 for a in p))
```
