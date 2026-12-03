```python
import itertools
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import sympy as sp

x = sp.Symbol("x")

def bounds(G):
    p = sp.Matrix(nx.to_numpy_array(G, dtype=int).tolist()).charpoly(x).as_poly()
    roots = [(Q(a), Q(b)) for (a, b), m in p.intervals(eps=sp.Rational(1, 2048))
             for _ in range(m)][::-1]
    E = S = Q(0)
    blow = Q(-1, 4)
    for a, b in roots[2:]:
        E += max(a+1, -b-1, 0)**2
        S += max(a, 0)**2
        if b <= -1:
            blow += b*(b+1)
        elif a >= 0:
            blow += a*(a+1)
        elif a != -1 or b != -1:
            blow -= Q(1, 4)
    return p, roots, E, S, blow

def reduced(G):
    return len({frozenset(G[v]) | {v} for v in G}) == len(G)

# Independent of the graph atlas: attach every possible neighborhood to
# each surviving representative. Never reject based on an upper estimate.
parents = [nx.empty_graph(0)]
for n in range(1, 8):
    children = []
    min_rejected = None
    tested = 0
    for P in parents:
        for mask in range(1 << (n-1)):
            H = P.copy()
            H.add_node(n-1)
            H.add_edges_from((u,n-1) for u in range(n-1) if mask >> u & 1)
            if not reduced(H):
                continue
            tested += 1
            p, roots, E, S, blow = bounds(H)
            if E+S >= Q(3,2):
                v = (E+S)*256
                min_rejected = v if min_rejected is None else min(min_rejected, v)
                continue
            if any(nx.is_isomorphic(H, K) for K in children):
                continue
            children.append(H)
            con = nx.is_connected(H)
            print("survivor", n, "edges", sorted(H.edges()),
                  "charpoly", sp.factor(p.as_expr()),
                  "uniform floor(256*DeltaLB)", int((256*blow)//1) if con and n >= 3 else None)
            assert not con or n < 3 or blow > 0
    print("order", n, "reduced extensions", tested, "survivors", len(children),
          "min floor(256*rejected cutoff LB)", None if min_rejected is None else min_rejected//1)
    parents = children
assert not parents

# Cross-check which filters reproduce the earlier, looser enumeration.
audit = Counter()
mins = {}
for G in nx.graph_atlas_g():
    n = len(G)
    if n < 1 or not reduced(G):
        continue
    p, roots, E, S, blow = bounds(G)
    if sum(b >= 0 for a,b in roots) > 3:
        continue
    if E + (max(roots[2][0], 0)**2 if n >= 3 else 0) >= 5:
        continue
    audit[n, "parents"] += 1
    if not nx.is_connected(G) or not any(
        not any(G.has_edge(i,j) for i,j in itertools.combinations(U,2))
        for U in itertools.combinations(G,3)
    ):
        continue
    audit[n, "triple cores"] += 1
    mins[n] = min(mins.get(n, blow), blow)
print("older filters through order 7:", sorted(audit.items()))
print("older triple-core uniform floor(256*DeltaLB):", {n:(256*v)//1 for n,v in mins.items()})
```
