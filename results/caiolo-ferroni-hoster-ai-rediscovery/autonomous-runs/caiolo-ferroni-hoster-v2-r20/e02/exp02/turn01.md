```python
from itertools import product
from math import comb
from functools import cache
from collections import Counter
import numpy as np
import sympy as sp

edges = [(i, 3+j) for i in range(3) for j in range(3)]
def components(mask):
    parent = list(range(6))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for e, (u, v) in enumerate(edges):
        if mask >> e & 1:
            parent[root(u)] = root(v)
    return len({root(i) for i in range(6)})

cc = [components(s) for s in range(512)]
bridges = [sum(1 << e for e in range(9)
               if s >> e & 1 and cc[s ^ (1 << e)] > cc[s]) for s in range(512)]
vectors = list(product(range(3), repeat=9))
ids = [[] for _ in range(14)]
for i, a in enumerate(vectors):
    s = sum(1 << e for e, n in enumerate(a) if n)
    single = sum(1 << e for e, n in enumerate(a) if n == 1)
    if not (bridges[s] & single):
        ids[sum(a)-6+cc[s]].append(i)
ids = [np.array(v, dtype=np.intp) for v in ids]
assert ids[0].tolist() == [0] and ids[13].tolist() == [len(vectors)-1]

# Rank-gap recurrence. Along each edge coordinate the three updates are
# the binomial subset sums f0, f0+f1, f0+2*f1+f2. All entries are Python ints.
H = [np.zeros((len(v), r+1), dtype=object) for r, v in enumerate(ids)]
for r in range(14):
    H[r][:, r] = (-1)**r
for k in range(13):
    width = max(1, k)
    if k:
        assert np.all(H[k][:, k] == 0)
    flat = np.zeros((len(vectors), width), dtype=object)
    flat[ids[k]] = H[k][:, :width]
    tensor = flat.reshape((3,)*9 + (width,))
    for e in range(9):
        v = np.moveaxis(tensor, e, 0)
        v[2] += 2*v[1] + v[0]
        v[1] += v[0]
    for r in range(k+1, 14):
        d = r-k
        contribution = flat[ids[r]]
        if d % 2 == 0:
            contribution = -contribution
        for j in range(d+1):
            H[r][:, j:j+width] += contribution

def gamma(h):
    n = len(h)-1
    remainder = h.copy()
    g = []
    for j in range(n//2+1):
        a = remainder[j]
        g.append(a)
        for i in range(n-2*j+1):
            remainder[i+j] -= a*comb(n-2*j, i)
    assert not any(remainder)
    while len(g) > 1 and g[-1] == 0:
        g.pop()
    return tuple(g)

z = sp.Symbol("z")
def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

@cache
def sturm(g):
    P = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    S = P.exquo(P.gcd(P.diff()))
    seq = S.sturm() if S.degree() else [S]
    vm = variations([p.LC()*(-1)**p.degree() for p in seq])
    v0 = variations([p.eval(0) for p in seq])
    vp = variations([p.LC() for p in seq])
    return int(S.degree()), vm, v0, vp

bad = []
checks = Counter()
by_rank = []
benchmarks = {}
for r, indices in enumerate(ids):
    distinct = set()
    for i, row in zip(indices, H[r]):
        if r:
            assert row[r] == 0
        h = [int(x) for x in row[:max(1, r)]]
        assert h == h[::-1] and h[0] > 0
        g = gamma(h)
        distinct.add(g)
        deg = len(g)-1
        sf, vm, v0, vp = sturm(g)
        checks[(deg, sf, vm, v0, vp)] += 1
        if sf != vm-v0 or v0 != vp or min(g) < 0:
            bad.append((vectors[i], r, h, g, (sf, vm, v0, vp)))
        if vectors[i] in [(1,)*9, (2,)*9]:
            benchmarks[vectors[i][0]] = (r, h, g, (sf, vm, v0, vp))
    by_rank.append((r, len(indices), len(distinct)))

print("Rank, bridgeless vectors, distinct gamma polynomials:", by_rank)
print("Bridgeless total including empty:", sum(map(len, ids)), "of", len(vectors))
print("(degree, square-free degree, V(-inf), V(0), V(+inf)): vector count")
print(sorted(checks.items()))
print("Distinct G across all ranks:", sturm.cache_info().currsize)
print("Simple and fully doubled benchmarks (rank, H ascending, G ascending, Sturm):", benchmarks)
print("Failures:", len(bad), "first:", bad[:1])
```
