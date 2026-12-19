```python
from itertools import combinations
from collections import Counter
import networkx as nx
import sympy as sp

V = list(combinations(range(1, 6), 2))
P = nx.Graph()
P.add_nodes_from(range(10))
P.add_edges_from((i, j) for i, j in combinations(P, 2)
                 if set(V[i]).isdisjoint(V[j]))
dist = dict(nx.all_pairs_shortest_path_length(P))
full = (1 << len(P)) - 1
def vertices(mask):
    return [v for v in P if (mask >> v) & 1]

transversals = [s for s in range(full + 1)
                if nx.is_bipartite(P.subgraph(vertices(full ^ s)))]
tau0 = min(s.bit_count() for s in transversals)
def packings(radius):
    return [s for s in range(full + 1)
            if all(dist[u][v] > radius for u, v in combinations(vertices(s), 2))]
Csets, Dsets = packings(2), packings(3)
hist = Counter()
for c in Csets:
    for d in Dsets:
        if c & d == 0:
            removed = c | d
            residual_tau = min((s & ~removed).bit_count() for s in transversals)
            hist[residual_tau] += 1
stars = [{i for i, p in enumerate(V) if 1 in p},
         {i for i, p in enumerate(V) if 2 in p and 1 not in p}]
assert stars[0].isdisjoint(stars[1]) and all(P.subgraph(x).size() == 0 for x in stars)
print("H0: order, size, diameter:", len(P), P.size(), nx.diameter(P))
print("bipartising deletion counts for k=0..3:",
      [sum(s.bit_count() == k for s in transversals) for k in range(4)])
print("minimum deletion witness:", [V[i] for i in sorted(set(P).difference(*stars))])
print("admissible ordered (C,D) by residual tau:", sorted(hist.items()))
print("tau(H0), q(H0):", tau0, min(hist))

# Symbolic propagation of the supplied one-step statistics, not an
# adjacency-level verification of Phi (no replacement rule was supplied).
n, tau = sp.symbols("n tau", integer=True)
nn, tt, cc, dd = 61*n, 12*n + tau, 6*n + tau, 6*n
print("change in 5*tau-n:", sp.expand((5*tt - nn) - (5*tau - n)))
print("C+D minus tau_next:", sp.expand(cc + dd - tt))
print("C_next,D_next as functions of N=n_next when 5*tau-n=5:")
N = sp.symbols("N", integer=True)
print([sp.expand(x.subs(tau, n/5 + 1).subs(n, N/61)) for x in (cc, dd)])
m, k = len(P), tau0
for t in range(1, 4):
    c, d = 6*m + k, 6*m
    m, k = 61*m, 12*m + k
    print("recurrence t,n,tau,C,D:", t, m, k, c, d)
```
