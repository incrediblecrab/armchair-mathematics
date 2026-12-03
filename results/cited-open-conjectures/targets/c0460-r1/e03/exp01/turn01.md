```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt

import networkx as nx
import sympy as sp

S = 10**12

@lru_cache(None)
def inv_bounds(p):
    # Integer bounds on S/sqrt(p), including exact squares.
    lo = isqrt(S*S // p)
    return lo, lo + int(p*lo*lo != S*S)

def exact_expr(c):
    return sum((n / sp.sqrt(p) for p, n in c.items() if n), sp.S.Zero)

def sign(c):
    lo = hi = 0
    for p, n in c.items():
        a, b = inv_bounds(p)
        lo += n * (a if n >= 0 else b)
        hi += n * (b if n >= 0 else a)
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    if lo == hi == 0:
        return 0
    s = sp.sign(sp.radsimp(exact_expr(c)))
    assert s in (-1, 0, 1)
    return int(s)

# b(d) <= (d-1)(1/sqrt(d-1)-1/sqrt(d))
#      = (1/sqrt(d))*sqrt(d-1)/(sqrt(d)+sqrt(d-1)) < 1/(2 sqrt(d)).
upper_numerators = []
for d in range(2, 9):
    l, u = (F(z, S) for z in inv_bounds(d))
    prev = F(inv_bounds(d-1)[1], S)
    u2 = F(inv_bounds(2)[1], S)
    bound = (d-2+u2)*(prev-l) + max(0, F(1, 2)-l)*u
    h = ceil(10000*bound)
    assert F(h, 10000) < F(2, 9)
    upper_numerators.append(h)
print("d=2..8: certified upper numerators over 10000:", upper_numerators)

corners = [(x+y)/2-x*y for x in (F(0), F(1, 3)) for y in (F(0), F(1, 3))]
assert max(corners) == F(2, 9)  # Bilinear, so a corner attains the maximum.
assert 2*18**2 > 25**2         # sqrt(2)-1/2-4*(2/9) > 0.
print("d>=9 corner values:", list(map(str, corners)),
      "; four-deletion residual = sqrt(2)-25/18 > 0")

# A cyclic necklace of k junctions. Between each consecutive pair put t
# internally disjoint two-edge paths, with no direct junction-junction edge.
# Attach a private leaves to EACH junction and b to EACH internal vertex.
# Rotation, reflection, and permutation within bundles make all nonbridges
# equivalent. Thus deleting (0,k) tests every nonbridge, not just a sample.
def profiles(G, k):
    out = []
    for v in range(len(G)):
        dist = nx.single_source_shortest_path_length(G, v)
        assert len(dist) == len(G)
        out.append((max(dist[j] for j in range(k)),
                    max(dist[j] for j in range(k, len(G)))))
    return out

def eccentricities(P, a, b):
    # Distances to pendant leaves are their parent's distance plus one.
    return [max(x + int(a > 0), y + int(b > 0)) for x, y in P]

ks = (4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 24, 32)
ts = (2, 3, 4, 6, 9, 16)
leaf_counts = (*range(11), 16, 32)
stats = Counter()
by_t = {}
best = None

for t in ts:
    local = Counter()
    for k in ks:
        G = nx.Graph()
        for i in range(k):
            for j in range(t):
                w = k + i*t + j
                G.add_edges_from(((i, w), (w, (i+1) % k)))
        assert G.number_of_edges()-len(G)+1 == k*(t-1)+1 >= 5
        P = profiles(G, k)
        G.remove_edge(0, k)
        Q = profiles(G, k)
        metrics = {}
        for A, B in ((0, 1), (1, 0), (1, 1)):
            ecc = eccentricities(P, A, B)
            metrics[A, B] = (min(ecc), min(eccentricities(Q, A, B)), ecc)

        for a in leaf_counts:
            for b in leaf_counts:
                if not (a or b):
                    continue
                local["tested"] += 1
                d, e = 2*t+a, 2+b
                delta = Counter({d*e: -1})
                for z, f, h in ((d, e, 2*t-1), (d, 1, a),
                                (e, d, 1), (e, 1, b)):
                    delta[(z-1)*f] += h
                    delta[z*f] -= h
                if sign(delta) <= 0:
                    local["nonpositive_delta"] += 1
                    continue
                r, rr, ecc = metrics[bool(a), bool(b)]
                if rr > r:
                    local["radius_raised"] += 1
                    continue
                local["survived"] += 1
                M = Counter({1: 1-r})
                for p, h in ((d*e, 2*k*t), (d, k*a), (e, k*t*b)):
                    M[p] += h
                if sign(M) < 0:
                    local["negative"] += 1
                diff = M.copy()
                if best is not None:
                    diff.subtract(best[0])
                if best is None or sign(diff) < 0:
                    hist = Counter(ecc)
                    for i, ev in enumerate(ecc):
                        h = a if i < k else b
                        if h:
                            hist[ev+1] += h
                    pairs = Counter()
                    for x, y, h in ((d, e, 2*k*t), (1, d, k*a), (1, e, k*t*b)):
                        if h:
                            pairs[tuple(sorted((x, y)))] += h
                    best = (M, (k, t, a, b), r, rr, hist, pairs, delta)
    stats.update(local)
    by_t[t] = local["survived"]

print("Counts (disjoint rejection reasons):", dict(stats))
print("Survivors by bundle width:", by_t)
if best is not None:
    M, pars, r, rr, hist, pairs, delta = best
    print("Least surviving margin: (k,t,a,b) =", pars,
          "; radius before/after =", (r, rr))
    print("Eccentricity multiplicities:", sorted(hist.items()))
    print("Unordered edge-degree multiplicities:", sorted(pairs.items()))
    print("M =", sp.simplify(exact_expr(M)),
          "; R(after)-R(before) =", sp.simplify(exact_expr(delta)))
```
