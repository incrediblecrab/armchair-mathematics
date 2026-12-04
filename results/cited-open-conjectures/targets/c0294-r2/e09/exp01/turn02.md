```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import numpy as np
from scipy.optimize import linprog

# Improve the alignment bound using a path distribution for each four-vertex
# tournament. Its expected completion probability lower-bounds the best path.
def graph(n, mask):
    a = [[0]*n for _ in range(n)]
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        a[i][j] = (mask >> k) & 1
        a[j][i] = 1 - a[i][j]
    return a

orders = list(permutations(range(4)))
pairs4 = list(combinations(range(4), 2))
canon = {}
for b in range(64):
    a = graph(4, b)
    copies = [(sum(a[p[i]][p[j]] << k for k, (i, j) in enumerate(pairs4)), p)
              for p in orders]
    t = min(h for h, p in copies)
    canon[b] = (t, [p for h, p in copies if h == t])
types = sorted({t for t, _ in canon.values()})
paths = [(t, p) for t in types for p in orders
         if all(graph(4, t)[i][j] for i, j in zip(p, p[1:]))]
h = len(paths)
rows = set()
for b in range(1024):
    a = graph(5, b)
    vals = [F(0)]*h
    deg = [min(sum(row), 4-sum(row)) for row in a]
    for x in range(5):
        rem = [i for i in range(5) if i != x]
        sub = sum(a[rem[i]][rem[j]] << k for k, (i, j) in enumerate(pairs4))
        t, isos = canon[sub]
        for j, (s, p) in enumerate(paths):
            if s == t:
                vals[j] += F(sum(a[x][rem[iso[p[0]]]] * a[rem[iso[p[-1]]]][x]
                                 for iso in isos), len(isos))
    rows.add(tuple([-v for v in vals] + [deg.count(i) for i in range(3)] + [0]))

# For a linear score on the degree distribution, the expectation is symmetric
# and multi-affine in four probabilities of sum 2. At a minimizer with as
# many boundary coordinates as possible, distinct interior coordinates are
# impossible: fixing their sum makes the score affine in their product.
profile_rows = set()
for ones in range(3):
    for m in range(5-ones):
        if not m and ones != 2:
            continue
        z = F(2-ones, m) if m else F(0)
        if not 0 <= z <= 1:
            continue
        ps = [F(1)]*ones + [z]*m + [F(0)]*(4-ones-m)
        pmf = [F(1)]
        for p in ps:
            pmf = [x*(1-p)+y*p for x, y in zip(pmf+[0], [0]+pmf)]
        profile_rows.add(tuple([0]*h + [-pmf[0]-pmf[4], -pmf[1]-pmf[3], -pmf[2], 1]))
ub = sorted(rows | profile_rows)
eq = [[int(s == t) for s, p in paths] + [0]*4 for t in types]
res = linprog([0]*(h+3)+[-1], A_ub=np.asarray(ub, float), b_ub=np.zeros(len(ub)),
              A_eq=eq, b_eq=np.ones(len(eq)), bounds=[(0, 1)]*h+[(None, None)]*4,
              method="highs")
assert res.success
q = [F(float(x)).limit_denominator(10**6) for x in res.x]
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
assert all(dot(row, q) <= 0 for row in ub) and all(dot(row, q) == 1 for row in eq)
assert all(0 <= x <= 1 for x in q[:h])
alpha = q[-1]
print("Exact alignment certificate: lambda at semidegrees 0,1,2 =", list(map(str, q[h:-1])),
      "D/r >=", str(alpha), "distinct tournament/profile inequalities", len(rows), len(profile_rows))
print("Canonical 4-tournament bitmask, path, nonzero probability:",
      [(t, p, str(w)) for (t, p), w in zip(paths, q) if w])
def margin(r):
    return (alpha*r-1)**2-(2*r-1)
first = next(r for r in range(3, 1000) if alpha*r > 1 and margin(r) > 0)
print("First sufficient r:", first, "adjacent margins:", str(margin(first-1)), str(margin(first)))

# Exact r=9 symmetry family: Cayley orientations on Z5 x Z9 with classes
# {i} x Z9. For displacement (d,s) with d in {1,2}, take the corresponding
# arc iff bit 9*(d-1)+s is set. Reverse displacements use the complementary bit.
# All 2^18 hosts are regular. Seek paths completed by BOTH pivots (0,0),(0,3);
# translating a path by 3 and 6 then gives the other two disjoint paths.
vertices = list(range(45))
def literal(u, v):
    i, x = divmod(u, 9)
    j, y = divmod(v, 9)
    d, s = (j-i) % 5, (y-x) % 9
    assert d
    if d <= 2:
        return 1 << (9*(d-1)+s), True
    return 1 << (9*(4-d)+(-s)%9), False

L = {(u, v): literal(u, v) for u, v in permutations(vertices, 2) if u//9 != v//9}
patterns = Counter()
for order in permutations(range(1, 5)):
    for vs in product(*(range(9*i, 9*i+9) for i in order)):
        arcs = [(0, vs[0]), (3, vs[0]), *zip(vs, vs[1:]), (vs[-1], 0), (vs[-1], 3)]
        pos = neg = 0
        for e in arcs:
            bit, sign = L[e]
            if sign:
                pos |= bit
            else:
                neg |= bit
        if not pos & neg:
            patterns[pos, neg] += 1

# Expand each signed pattern into multilinear monomials, then evaluate the
# resulting counting polynomial on the whole Boolean cube by subset sums.
counts = np.zeros(1 << 18, dtype=np.int64)
for (pos, neg), mult in patterns.items():
    u = neg
    while True:
        counts[pos | u] += (-mult if u.bit_count() & 1 else mult)
        if not u:
            break
        u = (u-1) & neg
for k in range(18):
    v = counts.reshape(-1, 2, 1 << k)
    v[:, 1, :] += v[:, 0, :]
print("Cayley paths: noncontradictory instances, distinct patterns:", sum(patterns.values()), len(patterns))
print("Cayley hosts, no splice, min, max, sum, min multiplicity:",
      len(counts), int(np.sum(counts == 0)), int(counts.min()), int(counts.max()),
      int(counts.sum()), int(np.sum(counts == counts.min())))
assert counts.sum() == sum(mult * (1 << (18-(p|n).bit_count())) for (p,n), mult in patterns.items())
for mask in [int(np.argmin(counts)), int(np.argmax(counts)), 0x215ab]:
    def arc(u, v):
        bit, sign = L[u, v]
        return bool(mask & bit) == sign
    assert all(sum(arc(u, v) for v in vertices if v//9 != u//9) == 18 for u in vertices)
    direct = 0
    example = None
    for order in permutations(range(1, 5)):
        for p in product(*(range(9*i, 9*i+9) for i in order)):
            if (all(arc(x, p[0]) and arc(p[-1], x) for x in (0, 3))
                    and all(arc(u, v) for u, v in zip(p, p[1:]))):
                direct += 1
                if example is None:
                    example = [9*(u//9)+(u%9+t)%9 for t in (0, 3, 6) for u in (0, *p)]
                    assert len(set(example)) == 15
                    assert all(arc(u,v) for u,v in zip(example, example[1:]+example[:1]))
    assert direct == counts[mask]
    print("Independently checked host mask, path count, 3-balanced witness:",
          hex(mask), direct, example)
```

