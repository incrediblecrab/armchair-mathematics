```python
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import networkx as nx

# S = n - 2R. Bound it on a long induced path P plus at most b+1 outsiders.
# Enclose every reciprocal square root by rationals; no floating-point decisions.
Q = 10**8
def inv_bounds(d):
    t = isqrt(Q*Q // d)
    return F(t, Q), F(t + (d*t*t != Q*Q), Q)

def sq_upper(a, d):
    assert a <= d
    return (inv_bounds(a)[1] - inv_bounds(d)[0])**2

for b in (1, 2, 3):
    D = b + 2
    leaf = sq_upper(1, D)
    ordinary = sq_upper(2, D)
    charge = max(sq_upper(2, d)/(d-2) for d in range(3, D+1))
    rows = []
    for s in range(b+2):  # number of graph leaves outside P
        A = (b+1)*D - (D-1)*s  # upper bound on all outsider incidences
        k = min(D, 2+s)         # upper bound on all graph leaves
        rows.append(k*leaf + A*(ordinary + 2*charge))
    U = max(rows)
    assert U < b
    print("b", b, "certified S <=", F(-(-U*1000 // 1), 1000),
          "maximizing outside-leaf count", rows.index(U))

def radius(G):
    return min(max(ds.values()) for _, ds in nx.all_pairs_shortest_path_length(G))

# Independent finite check of the subdivision lemma, including eccentricities
# of the new vertices in the BFS calculation.
steps = Counter()
counts = Counter()
for G in nx.graph_atlas_g():
    n = len(G)
    if n < 2 or not nx.is_connected(G):
        continue
    r = radius(G)
    b = n - 2*r
    if b in (1, 2, 3) and G.number_of_edges() >= n:
        S_hi = sum(sq_upper(*sorted((G.degree(u), G.degree(v)))) for u,v in G.edges())
        assert S_hi < b
        counts[b] += 1
    for u,v in G.edges():
        H = G.copy()
        H.remove_edge(u,v)
        H.add_edges_from([(u,n), (n,n+1), (n+1,v)])
        delta = radius(H) - r
        assert delta in (0, 1)
        steps[delta] += 1
print("atlas cyclic graphs checked by b:", sorted(counts.items()))
print("atlas double subdivisions by exact radius increase:", sorted(steps.items()))
```
