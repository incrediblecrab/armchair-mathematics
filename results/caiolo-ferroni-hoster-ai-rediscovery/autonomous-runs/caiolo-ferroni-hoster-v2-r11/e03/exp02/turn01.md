```python
from itertools import combinations, permutations
from fractions import Fraction
import numpy as np

edges = list(combinations(range(4), 2))
perms = [(0,) + p for p in permutations((1, 2, 3))]

def permute(J, p):
    return sum(1 << edges.index(tuple(sorted((p[i], p[j]))))
               for b, (i, j) in enumerate(edges) if J >> b & 1)

reps = sorted({min(permute(J, p) for p in perms) for J in range(64)})
assert len(reps) == 20
N = 1 << 14
sub = np.arange(N)
bits = [1 << i for i in range(14)]
parity = np.array([(-1)**s.bit_count() for s in range(N)], dtype=np.int64)

def factor(J, pair):
    forbidden = {(3 << (2*i)) | (3 << (2*j))
                 for b, (i, j) in enumerate(edges) if J >> b & 1}
    r = np.array([min(4, s.bit_count()) - (s in forbidden) for s in range(256)])
    p = 1 << (2*pair)
    s = np.arange(128)
    s = (s & (p-1)) | ((s & ~(p-1)) << 1)
    return r[s], r[s] == r[s | p]

def flags(rank):
    flat = np.ones(N, dtype=bool)
    for b in bits:
        flat &= ((sub & b) != 0) | (rank[sub | b] > rank)
    levels = [flat & (rank == j) for j in range(8)]
    assert np.array_equal(np.flatnonzero(levels[7]), [N-1])
    f = [0]*64
    f[0] = 1

    def extend(mask, first, prefix):
        for j in range(first, 7):
            m = mask | (1 << (j-1))
            v = np.where(levels[j], prefix, 0)
            f[m] = int(v.sum())
            if j < 6:
                for b in bits:
                    a = v.reshape(-1, 2*b)
                    a[:, b:] += a[:, :b]
                extend(m, j+1, v)

    extend(0, 1, np.ones(N, dtype=np.int64))
    h = f.copy()
    for b in (1, 2, 4, 8, 16, 32):
        for m in range(64):
            if m & b:
                h[m] -= h[m ^ b]
    assert min(h) >= 0
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    assert g[0] == -int(parity[rank == 7].sum())
    return tuple(g)

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def value(g, t):
    return ((g[3]*t + g[2])*t + g[1])*t + g[0]

rows = []
for left in (0, 2):
    lr, ls = factor(31, left)  # all edges except 23
    for J in reps:
        rr, rs = factor(J, 0)
        rank = (rr[:, None] + lr - (rs[:, None] & ls)).ravel()
        g = flags(rank)
        rows.append((left, J, J.bit_count(), (J & 7).bit_count(), g, disc(g)))

print("edge bits, low to high:", edges)
print("cases:", len(rows), "distinct cubics:", len({r[4] for r in rows}))
print("discriminant minimum:", min(rows, key=lambda r:r[5]))
print("discriminant maximum:", max(rows, key=lambda r:r[5]))
print("nonpositive discriminants:", [r for r in rows if r[5] <= 0])
print("gamma coefficient minima:", tuple(map(min, zip(*(r[4] for r in rows)))))
for left in (0, 2):
    rr = [r for r in rows if r[0] == left]
    lookup = {r[1]: r for r in rr}
    for J in (0, 1, 8, 63):
        print("sample (left, J, edges, degree0, gamma, discriminant):", lookup[J])
    base, inc, away = (lookup[J][4] for J in (0, 1, 8))
    u = tuple(y-x for x,y in zip(base,inc))
    v = tuple(y-x for x,y in zip(base,away))
    bad = [J for _,J,e,d,g,_ in rr if
           g != tuple(base[i]+d*u[i]+(e-d)*v[i] for i in range(4))]
    print("affine model (base, per incident edge, per other edge):", base, u, v,
          "exceptions:", bad)
    comparisons = [(a[5] > b[5]) - (a[5] < b[5]) for a in rr for b in rr
                   if a[2] == b[2] and a[3] > b[3]]
    print("higher degree at fixed edge count: discriminant smaller/equal/larger:",
          [comparisons.count(k) for k in (-1,0,1)])
for k in range(4, -11, -1):
    t = -Fraction(2)**k
    vals = [value(r[4], t)*t.denominator**3 for r in rows]
    print("cut, min and max of denominator^3 * G(cut):", t, min(vals), max(vals))
```
