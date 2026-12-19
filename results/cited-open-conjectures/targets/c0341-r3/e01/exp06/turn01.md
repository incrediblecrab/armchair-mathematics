```python
# Check whether the stated lengths and odd-girth condition determine the
# first diagonal LP. The hypothesis gives spoke lengths but no ladder
# incidence list. Keep the spokes and both nine-edge rims fixed throughout.
import networkx as nx
import numpy as np
from collections import Counter
from fractions import Fraction as F
from scipy.optimize import linprog

def first_instance(h):
    # Each gap between spokes contains a ladder. Its end rungs lie on
    # the two rims. h counts rail edges, not rungs.
    L = (1, 1, 2)
    G = nx.Graph()
    def S(i, j): return ("S", i % 3, j)
    def R(i, j, b): return ("R", i % 3, j, b)
    for i, d in enumerate(L):
        for j in range(d):
            G.add_edge(S(i, j), S(i, j+1))
        for j in range(h+1):
            G.add_edge(R(i, j, 0), R(i, j, 1))
            if j:
                for b in (0, 1):
                    G.add_edge(R(i, j-1, b), R(i, j, b))
        for bottom in (0, 1):
            j = bottom*h
            G.add_edge(S(i, bottom*d), R(i, j, 0))
            G.add_edge(R(i, j, 1), S(i+1, bottom*L[(i+1)%3]))
    def orbit(v):
        if v[0] == "S":
            _, i, j = v
            return ("S", min(i, (1-i)%3), min(j, L[i]-j))
        _, i, j, b = v
        return ("R", min((i, b), ((-i)%3, 1-b)), min(j, h-j))
    return G, orbit

def exact_lp(G, orbit):
    keys = sorted({orbit(v) for v in G})
    pos = {v: keys.index(orbit(v)) for v in G}
    sizes = tuple(Counter(pos.values())[i] for i in range(len(keys)))
    profiles = set()
    for I in nx.find_cliques(nx.complement(G)):
        r = [0]*len(keys)
        for v in I:
            r[pos[v]] += 1
        profiles.add(tuple(r))
    rows = sorted(profiles)
    res = linprog(-np.array(sizes), A_ub=np.asarray(rows),
                  b_ub=np.ones(len(rows)), bounds=(0, None), method="highs")
    assert res.success, res.message
    rat = lambda x: F(float(x)).limit_denominator(10**6)
    w = tuple(map(rat, res.x))
    lam = [(rows[i], rat(-z)) for i, z in enumerate(res.ineqlin.marginals)
           if z < -1e-10]
    # Check both sides exactly. The covering certificate uses each
    # representative independent set averaged over the two reflections.
    assert min(w) >= 0 and all(z >= 0 for _, z in lam)
    assert max(sum(a*b for a, b in zip(r, w)) for r in rows) <= 1
    assert all(sum(z*r[i] for r, z in lam) >= n for i, n in enumerate(sizes))
    W = sum(a*b for a, b in zip(sizes, w))
    assert W == sum(z for _, z in lam)
    return W

def odd_girth(G):
    D = nx.Graph()
    for u, v in G.edges:
        for p in (0, 1):
            D.add_edge((u, p), (v, 1-p))
    return min(nx.shortest_path_length(D, (u, 0), (u, 1)) for u in G)

for h in (5, 6):
    G, orbit = first_instance(h)
    assert nx.check_planarity(G)[0]
    g = odd_girth(G)
    assert g == 9
    x = exact_lp(G, orbit)
    print(f"s=1 t=4 rail_edges={h} n={len(G)} odd_girth={g} "
          f"exact_chi_f={x} gap_to_7/3={F(7,3)-x}", flush=True)
```
