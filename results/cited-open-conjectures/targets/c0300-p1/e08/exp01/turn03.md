```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Self-contained: the runner does not preserve files between turns.
G = nx.Graph()
for i in range(6):
    G.add_edges_from([(i, (i+1)%6), (6+i, 6+(i+1)%6),
                      (i, 12+2*i), (6+i, 13+2*i)])
G.add_edges_from((12+i, 12+(i+1)%12) for i in range(12))
assert max(map(len, nx.find_cliques(nx.complement(G)))) == 9

# Vertices of {y >= 0 : sum y = 8, each of four bit marginals = 3}.
def basic(B):
    rows = [[F(1)]*5 + [F(8)]]
    rows.extend([F((m >> i) & 1) for m in B]+[F(3)] for i in range(4))
    for j in range(5):
        h = next((h for h in range(j, 5) if rows[h][j]), None)
        if h is None:
            return None
        rows[h], rows[j] = rows[j], rows[h]
        k = rows[j][j]
        rows[j] = [v/k for v in rows[j]]
        for h in range(5):
            if h != j and (k := rows[h][j]):
                rows[h] = [a-k*b for a,b in zip(rows[h], rows[j])]
    x = [F(0)]*16
    for m,row in zip(B, rows):
        x[m] = row[-1]
    return tuple(x) if min(x) >= 0 else None

laws = sorted({x for B in combinations(range(16), 5) if (x := basic(B)) is not None})
assert len(laws) == 130
assert all(sum(y) == 8 and all(sum(y[m] for m in range(16) if m>>i&1) == 3
                               for i in range(4)) for y in laws)
print("Exact exterior vertices:", len(laws), flush=True)

def integerize(values):
    f = [F(float(x)).limit_denominator(10**7) for x in values]
    d = lcm(*(x.denominator for x in f))
    return [int(x*d) for x in f], d

for edge,p in [((0,1),(12,5,2,14)), ((0,12),(5,1,13,23)),
               ((12,13),(23,0,14,6))]:
    H = G.copy()
    H.remove_nodes_from(edge)
    vs = sorted(H)
    assert set(p) == {v for v in H if H.degree(v) == 2}
    n = len(vs)
    # Conditional on exterior mask t, every side set must avoid p[t].
    # A conditional set may be extended to a maximal one in that induced graph.
    cols = []
    bymask = []
    for t in range(16):
        K = H.subgraph(set(H)-{p[i] for i in range(4) if t>>i&1})
        C = [tuple(vs.index(v) for v in I) for I in nx.find_cliques(nx.complement(K))]
        assert C
        bymask.append(C)
        cols.extend((t,I) for I in C)
    rr,cc,vv = [],[],[]
    for j,(t,I) in enumerate(cols):
        rr.extend(I); cc.extend([j]*len(I)); vv.extend([-1]*len(I))
        rr.append(n+t); cc.append(j); vv.append(1)
    h = len(cols)
    rr.extend(range(n)); cc.extend([h]*n); vv.extend([1]*n)
    M = coo_matrix((vv,(rr,cc)), shape=(n+16,h+1)).tocsc()
    obj = np.zeros(h+1); obj[-1] = -1
    counts = Counter()
    failures = []
    for y in laws:
        support = {t for t in range(16) if y[t]}
        indices = [j for j,(t,I) in enumerate(cols) if t in support] + [h]
        N = M[:,indices].tocsr()
        res = linprog(obj[indices], A_ub=N[:n], b_ub=np.zeros(n),
                      A_eq=N[n:], b_eq=np.asarray(y,dtype=float), method="highs-ds")
        if not res.success:
            raise RuntimeError(res.message)
        active = np.flatnonzero(res.x[:-1])
        x,d = integerize([res.x[a] for a in active]+[res.x[-1]])
        assert min(x) >= 0
        cover, mass = [0]*n, [0]*16
        for a,k in zip(active,x[:-1]):
            t,I = cols[indices[a]]
            mass[t] += k
            for i in I:
                cover[i] += k
        assert all(mass[t] == d*y[t] for t in range(16)) and min(cover) >= x[-1]
        r = F(x[-1],d)
        w,_ = integerize(-res.ineqlin.marginals)
        assert min(w) >= 0 and sum(w) > 0
        upper = sum(y[t]*max(sum(w[i] for i in I) for I in bymask[t])
                    for t in support)/sum(w)
        assert upper == r
        counts[r] += 1
        if r < 3:
            failures.append((r,[(t,str(y[t])) for t in sorted(support)]))
    print("Deletion",edge,"cyclic ports",p,"exact optimum in units of 1/8:",
          {str(k):v for k,v in sorted(counts.items())},flush=True)
    print("Nonextendible abstract laws:",len(failures),
          "worst:", min(failures) if failures else None,flush=True)
```
