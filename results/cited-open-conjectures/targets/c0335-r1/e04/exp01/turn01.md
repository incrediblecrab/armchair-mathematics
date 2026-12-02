```python
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import comb
import sympy as sp

def full_tree(d, h):
    levels = [[()]]
    for j in range(h):
        levels.append([v + (i,) for v in levels[-1]
                       for i in range(d if j == 0 else d - 1)])
    V = sum(levels, [])
    def lca(u, v):
        return next((i for i, (x, y) in enumerate(zip(u, v)) if x != y),
                    min(len(u), len(v)))
    D = [[len(u) + len(v) - 2*lca(u, v) for v in V] for u in V]
    return V, D, len(V) - len(levels[-1]), lca

def bounds(D, holes):
    keep = [i for i in range(len(D)) if i not in holes]
    A = [[D[i][j] for j in keep] for i in keep]
    x = [1]*len(A)
    for r in range(33):
        y = [sum(a*b for a, b in zip(row, x)) for row in A]
        if r == 32:
            ratios = [F(b, a) for a, b in zip(x, y)]
            return min(ratios), max(ratios)
        x = y

def enclosure(lo, hi):
    s = 10**9
    return (lo*s).__floor__(), (hi*s).__ceil__()

for d, h in [(3, 3), (3, 4), (4, 3)]:
    V, D, first, lca = full_tree(d, h)
    t = sp.Integer(2)
    R = (t*sp.eye(len(V)) - sp.Matrix(D)).inv(method="DM")
    p = {h: t + 2}
    for j in range(h-1, 0, -1):
        p[j] = 2 + d*t - (d-1)*t**2/p[j+1]
    c = {j: 2*sp.prod((t/p[r])**2 for r in range(j+1, h+1))/(t*p[j])
         for j in range(1, h)}
    a = R[first, -1]
    for u, v in product(range(first, len(V)), repeat=2):
        expected = a + int(u == v)/(t+2) - sum(
            c[j] for j in c if j <= lca(V[u], V[v]))
        assert R[u, v] == expected
    print("leaf block verified: (degree,height) =", (d,h),
          "t =", t, "a =", a, "c in depth order =", list(c.values()))

    pair = {}
    u = len(V)-1
    for j in range(h):
        v = next(v for v in range(first, u) if lca(V[u], V[v]) == j)
        pair[j] = bounds(D, {u,v})
    print("two holes: gap above suffix by LCA depth, endpoints / 10^9:",
          {j: enclosure(pair[j][0]-pair[h-1][1], pair[j][1]-pair[h-1][0])
           for j in range(h-1)})

V, D, first, _ = full_tree(3, 3)
def orbit(mask):
    return tuple(sorted(tuple(sorted(((mask >> (b+i)) & 3).bit_count()
                                     for i in (0,2))) for b in (0,4,8)))

reps, counts = {}, defaultdict(int)
for mask in range(1 << 12):
    key = orbit(mask)
    reps.setdefault(key, mask)
    counts[mask.bit_count()] += 1
assert all(counts[k] == comb(12,k) for k in range(13))
cert = {key: bounds(D, {first+i for i in range(12) if mask >> i & 1})
        for key, mask in reps.items()}
gaps = []
for k in range(13):
    suffix = orbit(((1 << k)-1) << (12-k))
    for key, mask in reps.items():
        if mask.bit_count() == k and key != suffix:
            lo, hi = cert[key][0]-cert[suffix][1], cert[key][1]-cert[suffix][0]
            gaps.append((lo, hi, k, tuple(i for i in range(12) if mask >> i & 1)))
gaps.sort()
lo, hi, k, holes = gaps[0]
print("exhaustive (3,3): rooted classes =", len(reps), "rivals =", len(gaps),
      "strictly separated =", sum(g[0] > 0 for g in gaps))
print("nearest: k =", k, "zero-based lexicographic holes =", holes,
      "gap endpoints / 10^9 =", enclosure(lo, hi),
      "separated from next gap =", hi < gaps[1][0])
```
