```python
from itertools import product, combinations
from math import comb, factorial
from collections import Counter
import numpy as np
import sympy as sp

def flag_gamma(n, lines):
    # Independent of the single-line recurrence: count flags of actual labeled flats.
    E = (1 << n) - 1
    assert all(3 <= L.bit_count() <= n-3 and L & E == L for L in lines)
    assert all((L & K).bit_count() <= 1 for L, K in combinations(lines, 2))
    A = np.arange(E + 1, dtype=np.int64)
    size = np.array([a.bit_count() for a in range(E + 1)], dtype=np.int64)
    primal = np.minimum(size, 3)
    for L in lines:
        primal[((A & (E ^ L)) == 0) & (size >= 2)] = 2
    rank = size - 3 + primal[E ^ A]
    r = n - 3
    flat = np.ones(E + 1, dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((A & bit) != 0) | (rank[A | bit] > rank)
    levels = [flat & (rank == j) for j in range(r)]
    assert flat[0] and flat[E] and rank[0] == 0 and rank[E] == r

    # For any fixed rank set, every flag extends to a maximal flag, and
    # every maximal flag is induced by a permutation. All zeta sums fit.
    assert factorial(n) < np.iinfo(np.int64).max
    h = [0] * (1 << (r-1))
    def flags(mask, last, below):
        h[mask] = int(below[E])
        for j in range(last + 1, r):
            v = np.where(levels[j], below, 0)
            for i in range(n):
                b = 1 << i
                w = v.reshape(-1, 2*b)
                w[:, b:] += w[:, :b]
            flags(mask | (1 << (j-1)), j, v)
    flags(0, 0, np.ones(E + 1, dtype=np.int64))
    for i in range(r-1):
        bit = 1 << i
        for m in range(len(h)):
            if m & bit:
                h[m] -= h[m ^ bit]
    assert min(h) >= 0
    g = [0] * ((r-1)//2 + 1)
    for asc in range(1 << (r-2)):
        if not (asc & (asc << 1)):
            g[asc.bit_count()] += h[(len(h)-1) ^ asc]
    assert g[0] == comb(n-1, 3) - sum(comb(L.bit_count(), 3) for L in lines)
    return tuple(g)

def H_from_g(n, g):
    D = n-4
    return tuple(sum(c * comb(D-2*i, j-i) for i, c in enumerate(g)
                     if i <= j <= D-i) for j in range(D+1))

def check(n, name, cases):
    base = flag_gamma(n, [])
    sizes = {L.bit_count() for lines in cases for L in lines}
    single = {s: flag_gamma(n, [(1 << s)-1]) for s in sizes}
    for lines in cases:
        m = Counter(L.bit_count() for L in lines)
        pred = tuple(b + sum(k*(single[s][j]-b) for s, k in m.items())
                     for j, b in enumerate(base))
        actual = flag_gamma(n, lines)
        assert pred == actual
        t = sp.Symbol("t")
        P = sp.Poly.from_list(list(reversed(actual)), t, domain=sp.QQ)
        Q = P.sqf_part()
        print(name, "histogram", dict(m), "G", actual, "H*", H_from_g(n, actual),
              "(deg,degQ,negative roots)", (P.degree(), Q.degree(), Q.count_roots(-sp.oo, 0)),
              flush=True)

# Nonisomorphic primal matroids with identical histograms.
check(8, "two 4-lines", [[0b00001111, 0b11110000], [0b00001111, 0b01111000]])

points = [v for v in product(range(3), repeat=3) if next((x for x in v if x), 0) == 1]
plane = [sum(1 << j for j, v in enumerate(points)
             if sum(x*y for x, y in zip(v, a)) % 3 == 0) for a in points]
assert len(plane) == 13 and all(L.bit_count() == 4 for L in plane)
check(13, "PG(2,3)", [plane])
check(14, "PG(2,3) plus a point on one line", [[plane[0] | (1 << 13)] + plane[1:]])

assert flag_gamma(14, [(1 << 11)-1]) == (121, 188234, 10586388, 89290155, 134682870, 18873668)
print("11-point single-line benchmark independently reproduced")
```
