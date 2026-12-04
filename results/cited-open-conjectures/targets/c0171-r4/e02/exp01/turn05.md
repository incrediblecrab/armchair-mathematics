```python
from collections import Counter
from fractions import Fraction
from math import isqrt
import networkx as nx

def chains(G):
    ends = {v for v, d in G.degree() if d != 2}
    seen, lengths = set(), []
    for u in ends:
        for v in G[u]:
            if frozenset((u, v)) in seen:
                continue
            a, z, k = u, v, 1
            seen.add(frozenset((a, z)))
            while z not in ends:
                w, = (w for w in G[z] if w != a)
                a, z, k = z, w, k + 1
                seen.add(frozenset((a, z)))
            lengths.append((u, z, k))
    if ends:
        assert len(seen) == G.number_of_edges()
    return lengths

# Independent small-order coverage check, without generating graphs by edge insertion.
atlas = Counter()
for G in nx.graph_atlas_g():
    if len(G) < 2 or not nx.is_connected(G) or G.number_of_edges() < len(G):
        continue
    E = chains(G)
    if E and all(3 <= k <= 4 if u == v else 1 <= k <= 3 for u, v, k in E):
        b = len(G) - 2*nx.radius(G)
        if b in (1, 2, 3):
            atlas[b] += 1
assert atlas == {1: 13, 2: 73, 3: 675}
print("independent atlas counts for reduced non-cycle cyclic graphs:", sorted(atlas.items()))

# Rebuild the three minimizers without using their kernel encodings.
Q = 10**12
for b in (1, 2, 3):
    G = nx.cycle_graph(3)
    G.add_edges_from((0, i) for i in range(3, 3+b))
    G.add_edge(1, 3+b)
    ecc = nx.eccentricity(G)
    r = min(ecc.values())
    P = Counter(G.degree(u)*G.degree(v) for u, v in G.edges())
    assert len(G)-2*r == b and r == 2
    lo = hi = -Q*r
    for p,k in P.items():
        z = isqrt(Q*Q//p)
        lo += k*z
        hi += k*(z + (p*z*z != Q*Q))
    assert 0 < lo <= hi < Q
    if b == 1:
        assert 2*hi < Q  # smaller than the odd-cycle gap
    print("b", b, "eccentricities", sorted(Counter(ecc.values()).items()),
          "degree products", sorted(P.items()), "gap in", (Fraction(lo,Q), Fraction(hi,Q)))
```
