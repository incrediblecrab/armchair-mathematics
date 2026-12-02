```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

V = range(16)
edges = {(u, v) for u, v in combinations(V, 2) if u // 2 != v // 2}
missing = set(combinations(V, 2)) - edges
assert sorted(v for pair in missing for v in pair) == list(V)
d = len(V) - 1  # Connected graph: edge differences span the zero-sum hyperplane.

# From the edge vectors, polar potentials satisfy |w_u-w_v| <= 1 on edges,
# modulo constants. At a polar vertex the tight edges must connect V:
# otherwise an unanchored component can shift slightly in either direction.
# Hence potentials at vertices are integral after setting their minimum to 0.
# The graph has diameter 2. If the range is 2, the extrema must be a missing
# pair, unique since missing edges are disjoint; all other entries are 1.
# Conversely these potentials and every 0/1 potential are feasible. Thus a
# zero-sum x belongs to mP iff its positive mass is <= m (the 0/1 tests)
# and |x_u-x_v| <= m on each missing pair (the range-2 tests).
def lattice_count(m):
    pair = Counter()
    for a in range(-m, m + 1):
        for b in range(-m, m + 1):
            p = max(a, 0) + max(b, 0)
            q = max(-a, 0) + max(-b, 0)
            if abs(a - b) <= m and max(p, q) <= m:
                pair[p, q] += 1
    states = {(0, 0): 1}
    for _ in missing:
        nxt = Counter()
        for (u, v), c in states.items():
            for (p, q), k in pair.items():
                if u + p <= m and v + q <= m:
                    nxt[u + p, v + q] += c * k
        states = nxt
    return sum(states[h, h] for h in range(m + 1))

values = [lattice_count(m) for m in range(d + 1)]
assert values[1] == 1 + 2 * len(edges)
print("H(0)..H(15):", values)
print("Ehrhart numerator:", [
    sum((-1)**j * comb(d + 1, j) * values[k-j] for j in range(k + 1))
    for k in range(d + 1)
])

# Newton interpolation from the counts, independent of the claimed A_k.
# P(t) = 2^d d! H((t-1)/2), in ascending coefficient order.
scale = 2**d * factorial(d)
P = [0] * (d + 1)
basis = [1]
row = values
for k in range(d + 1):
    weight = row[0] * 2**(d-k) * (factorial(d) // factorial(k))
    for j, b in enumerate(basis):
        P[j] += weight * b
    basis = [a - (2*k + 1)*b for a, b in zip([0] + basis, basis + [0])]
    row = [b - a for a, b in zip(row, row[1:])]

assert all(sum(c*(2*m + 1)**j for j, c in enumerate(P)) == scale*v
           for m, v in enumerate(values))
assert P[d] and not any(P[::2])

# F(y) = i P(2iy)/scale. Evaluate F and both derivatives by exact Horner.
F = [Fraction((-1)**((j+1)//2) * 2**j * c, scale) for j, c in enumerate(P)]
r = Fraction(5, 8)
v = v1 = v2 = Fraction(0)
for c in reversed(F):
    v2, v1, v = r*v2 + 2*v1, r*v1 + v, r*v + c
print("F, F', F'' at 5/8:", str(v), str(v1), str(v2))
print("F'^2 - F F'':", v1*v1 - v*v2)
```
