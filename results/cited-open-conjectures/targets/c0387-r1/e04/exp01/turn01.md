```python
from itertools import product
from math import comb
from collections import Counter
import numpy as np
import sympy as sp

# Order: (1,+), (1,-), (2,+), (2,-), (3,+), (3,-).
cases = list(product((1, 2), (1, 2), *([range(3)] * 4)))
dim = {m: 3 + sum(m) for m in cases}
L = {m: [] for m in cases}
assert len(cases) == 324

for k in range(max(dim.values()) + 2):
    x = np.indices((2*k + 1,) * 3, dtype=np.int64).reshape(3, -1) - k
    widths = [
        2*k + 1 - np.maximum(-x[i], x[(i+2) % 3])
                - np.maximum(x[i], sign*x[(i+1) % 3])
        for i in range(3) for sign in (1, -1)
    ]
    assert all(w.min() >= 1 and w.max() <= 2*k + 1 for w in widths)
    active = [m for m in cases if k <= dim[m] + 1]

    # Each partial product fits in int64; the dot products use Python integers.
    assert (2*k + 1)**6 < 2**63
    def partial(offset, exponents):
        a, b, c = exponents
        return (widths[offset]**a * widths[offset+1]**b
                * widths[offset+2]**c).astype(object)

    left = {p: partial(0, p) for p in {m[:3] for m in active}}
    right = {p: partial(3, p) for p in {m[3:] for m in active}}
    for m in active:
        L[m].append(int(left[m[:3]] @ right[m[3:]]))

# Independent check on the smallest case using the four original inequalities,
# allowing every possible auxiliary value, including those outside [-k,k].
small = (1, 1, 0, 0, 0, 0)
for k, expected in enumerate(L[small]):
    total = 0
    for a, b, c in product(range(-k, k+1), repeat=3):
        ways = 1
        for sign in (1, -1):
            ways *= sum(y >= -k-a and y >= -k+c and y <= k-a and y <= k-sign*b
                        for y in range(-2*k, 2*k+1))
        total += ways
    assert total == expected

H, G = {}, {}
for m, counts in L.items():
    d = dim[m]
    h = [sum((-1)**a * comb(d+1, a) * counts[j-a] for a in range(j+1))
         for j in range(d+2)]
    assert h.pop() == 0 and h == h[::-1] and h[0] == 1
    g = []
    for i in range(d//2 + 1):
        g.append(h[i] - sum(v * comb(d-2*a, i-a) for a, v in enumerate(g)))
    for j in range(d+1):
        assert h[j] == sum(v * comb(d-2*a, j-a) for a, v in enumerate(g)
                           if 0 <= j-a <= d-2*a)
    H[m], G[m] = tuple(h), tuple(g)

entries = [(v, m, i) for m, g in G.items() for i, v in enumerate(g) if i]
negative = sorted(e for e in entries if e[0] < 0)
print("cases, distinct gamma vectors, nonconstant entries, zeros, negatives:",
      len(cases), len(set(G.values())), len(entries),
      sum(v == 0 for v, _, _ in entries), len(negative))
print("d : (cases, minimum gamma_1, ..., minimum gamma_floor(d/2))")
for d in sorted(set(dim.values())):
    group = [G[m] for m in cases if dim[m] == d]
    print(d, (len(group), *(min(col) for col in list(zip(*group))[1:])))
print("minimizing nonconstant entry (value, multiplicities, index):", min(entries))

# Exact root diagnostic for the same family, counting distinct roots of the
# squarefree part; equivalently, test whether every gamma root is negative real.
u = sp.Symbol("u")
bad = set()
for g in set(G.values()):
    p = sp.Poly.from_list(list(reversed(g)), u, domain=sp.QQ).sqf_part()
    if p.count_roots(-sp.oo, 0) != p.degree():
        bad.add(g)
print("cases without entirely negative real gamma roots:", sum(G[m] in bad for m in cases))

examples = [small, (1, 1, 1, 1, 1, 1), (2, 2, 2, 2, 2, 2), min(entries)[1]]
if negative:
    examples.append(negative[0][1])
if bad:
    examples.append(next(m for m in cases if G[m] in bad))
for m in dict.fromkeys(examples):
    print("m =", m, "d =", dim[m], "L(0..floor(d/2)) =", L[m][:dim[m]//2+1],
          "h* =", H[m], "gamma =", G[m])
```
