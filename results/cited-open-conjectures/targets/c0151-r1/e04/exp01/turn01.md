```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def adjacency(edges):
    return np.array([[int(a.isdisjoint(b)) for b in edges] for a in edges], dtype=int)

def rational_prob(x):
    v = [F(float(max(0, y))).limit_denominator(10**6) for y in x]
    return np.array([y / sum(v) for y in v], dtype=object)

counts = Counter()
by_size = Counter()
uniform_dense = []
for g in nx.graph_atlas_g():
    if len(g) != 7:
        continue
    counts["seven-point support orbits"] += 1
    edges = [frozenset(e) for e in g.edges()]
    matchings = [t for t in combinations(edges, 3) if len(frozenset.union(*t)) == 6]
    if not matchings:
        counts["triangle-free"] += 1
        continue
    independent = [[e for e in edges if v in e] for v in g]
    independent += [[e for e in edges if e <= t] for t in map(frozenset, combinations(g, 3))]
    if any(all(any(e in I for e in t) for t in matchings) for I in independent):
        counts["independent set hits every triangle"] += 1
        continue
    B = adjacency(edges)
    k = len(B)
    lp = linprog([0]*k + [-1], A_ub=np.c_[-B, np.ones(k)], b_ub=np.zeros(k),
                 A_eq=[[1]*k+[0]], b_eq=[1], bounds=(0, None), method="highs")
    assert lp.success
    primal = min(B @ rational_prob(lp.x[:k]))
    dual = max(B @ rational_prob(-lp.ineqlin.marginals))
    assert primal <= dual
    if dual <= F(4, 9):
        counts["excluded by exact dual"] += 1
        continue
    assert primal > F(4, 9)
    counts["strict degree feasible"] += 1
    by_size[k] += 1
    if 9*int(B.sum()) > 5*k*k and 9*int(B.sum(axis=1).min()) > 4*k:
        uniform_dense.append((sorted(tuple(sorted(e)) for e in edges), F(int(B.sum()), k*k)))
print("Support census (includes empty support):", dict(counts))
print("Strict survivors by cell count:", sorted(by_size.items()))
print("Uniform survivors above 5/9:", uniform_dense)

# The cycle support: cell i represents {i,(i+1) mod 7}.
edges = [frozenset((i, (i+1)%7)) for i in range(7)]
B = adjacency(edges)
ij = list(combinations(range(7), 2))
parts = [c for c in product(range(3), repeat=7)
         if c[0] == 0 and all(c[i] <= 1+max(c[:i]) for i in range(1,7))]
C = np.array([[7 if B[i,j] and c[i] == c[j] else
               -1 if not B[i,j] and c[i] != c[j] else 0
               for i,j in ij] for c in parts], dtype=np.int64)
print("Cycle partitions, uniform minimum 7M-X (unit cell sizes):", len(C), min(C.sum(axis=1)))

# Also use the stronger density cutoff 16/27 justified by the cycle core's
# four-coloring (0,0,1,1,2,2,3). Search exact integer compositions in batches.
ii, jj = np.array(ij).T
found = None
tested = 0
for n in range(7, 29):
    cuts = combinations(range(1,n), 6)
    from itertools import islice
    while True:
        batch = list(islice(cuts, 8192))
        if not batch:
            break
        w = np.diff(np.array(batch), axis=1, prepend=0, append=n)
        w = w[(w[:,0] == w.max(axis=1)) & (w[:,1] <= w[:,6])]
        d = w @ B
        w = w[(9*d.min(axis=1) > 4*n) & (27*(w*d).sum(axis=1) > 16*n*n)]
        tested += len(w)
        if not len(w):
            continue
        scores = (w[:,ii] * w[:,jj]) @ C.T
        bad = np.flatnonzero(scores.min(axis=1) > 0)
        if len(bad):
            h = bad[0]
            x = w[h]
            found = (tuple(map(int,x)), F(int(x@B@x),n*n), F(int((B@x).min()),n),
                     int(scores[h].min()), parts[int(scores[h].argmin())])
            break
    if found:
        break
print("Cycle rows tested above stronger cutoff:", tested, "first failure:", found)
weights = found[0] if found else (1,)*7
A = sp.Matrix(B.tolist()) * sp.diag(*weights)
p = A.charpoly().as_poly()
print("Spectral check for", weights, ":", sp.factor(p.as_expr()),
      "isolators and multiplicities:", p.intervals(eps=sp.Rational(1,10000)))
```
