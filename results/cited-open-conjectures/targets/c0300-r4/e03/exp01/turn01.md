```python
from pathlib import Path
from shutil import which
from itertools import combinations, permutations
from collections import Counter
from functools import cache
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

print("catalogue candidates:", sorted(str(p) for p in Path(".").iterdir()
      if p.suffix.lower() in {".g6", ".s6", ".graph6", ".sparse6"}
      or any(s in p.name.lower() for s in ("catalog", "tight", "graph6", "plantri"))))
print("generators:", {s: which(s) for s in
      ("geng", "nauty-geng", "multig", "nauty-multig", "plantri", "planarg", "nauty-planarg")})

def hull(G):
    n = len(G)
    assert set(G) == set(range(n)) and nx.is_connected(G)
    planar, embedding = nx.check_planarity(G)
    assert planar and max(dict(G.degree()).values()) <= 3
    embedding.check_structure()
    assert not any(nx.triangles(G).values())
    maximal = list(nx.find_cliques(nx.complement(G)))
    k = max(map(len, maximal))
    assert 8*k == 3*n
    M = sorted(tuple(sorted(S)) for S in maximal if len(S) == k)
    A = np.array([[1]*len(M)] + [[int(v in S) for S in M] for v in range(n)])
    b = [8] + [3]*n
    lp = linprog(np.zeros(len(M)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
    if lp.success:
        J = np.flatnonzero(lp.x > 0)
        B = sp.Matrix(A[:, J].tolist())
        x, free = B.gauss_jordan_solve(sp.Matrix(b))
        assert not free.rows and B*x == sp.Matrix(b) and all(t >= 0 for t in x)
        cert = [(M[int(j)], str(t/8)) for j, t in zip(J, x) if t]
        return k, len(M), "feasible", cert
    assert lp.status == 2, lp.message
    dual = linprog([-3]*n + [8], A_ub=np.column_stack((A[1:].T, -np.ones(len(M)))),
                   b_ub=np.zeros(len(M)), bounds=[(0, 1)]*n + [(None, None)], method="highs-ds")
    assert dual.success and dual.fun < 0
    d = 8
    while True:
        r = [Fraction(float(t)).limit_denominator(d) for t in dual.x[:n]]
        L = lcm(*(t.denominator for t in r))
        a = [int(L*t) for t in r]
        a = [t-min(a) for t in a]
        if 8*max(sum(a[v] for v in S) for S in M) < 3*sum(a):
            break
        d *= 2
        if d > 2**40:
            raise ArithmeticError("floating separator did not yield an exact witness")
    w = [t+1+sum(a) for t in a]
    closed = [(1 << v) | sum(1 << u for u in G[v]) for v in range(n)]
    @cache
    def mwis(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length()-1
        return max(mwis(mask ^ bit), w[v]+mwis(mask & ~closed[v]))
    W = mwis((1 << n)-1)
    assert 8*W < 3*sum(w)
    return k, len(M), "outside", dict(edges=sorted(G.edges()), a=a, w=w, W=W,
                                       lhs=8*W, rhs=3*sum(w))

H = nx.cycle_graph(8)
H.add_edges_from([(0, 4), (1, 5)])
Q = nx.cycle_graph(16)
Q.add_edges_from([(0, 12), (2, 11), (5, 9), (1, 13), (3, 10), (4, 8)])
reps = [("8-core", H), ("logged C16", Q)]
base = nx.disjoint_union(H, H)
term = [v for v in H if H.degree(v) == 2]
counts = Counter()
for t in range(1, len(term)+1):
    for U in combinations(term, t):
        for V in permutations(term, t):
            G = base.copy()
            G.add_edges_from((u, v+8) for u, v in zip(U, V))
            ok = nx.check_planarity(G)[0]
            counts[t, ok] += 1
            if ok and not any(len(R) == 16 and nx.is_isomorphic(G, R) for _, R in reps):
                reps.append((f"two cores + {list(zip(U, (v+8 for v in V)))}", G))
print("two-core matchings (size, planar):", sorted(counts.items()))
for name, G in reps:
    k, m, status, cert = hull(G)
    print(name, "n", len(G), "alpha", k, "#maximum", m, status, cert, flush=True)
```
