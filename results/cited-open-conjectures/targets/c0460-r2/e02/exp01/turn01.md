```python
from collections import Counter
from math import isqrt
import networkx as nx

# Check the radius lemma by BFS, including the proposed choice of a new center.
changes = Counter()
degree_two_cases = 0
for G in nx.graph_atlas_g():
    if len(G) < 2 or not nx.is_connected(G):
        continue
    ecc = nx.eccentricity(G)
    r = min(ecc.values())
    c = next(v for v in G if ecc[v] == r)
    dist = nx.single_source_shortest_path_length(G, c)
    x, y = len(G), len(G) + 1
    for a, b in G.edges():
        if dist[a] > dist[b]:
            a, b = b, a
        H = G.copy()
        H.remove_edge(a, b)
        H.add_edges_from(((a, x), (x, y), (y, b)))
        if dist[a] == dist[b]:
            z = c
        elif c == a:
            z = x
        else:
            z = nx.shortest_path(G, c, a)[1]
        he = nx.eccentricity(H)
        assert he[z] <= r + 1
        changes[min(he.values()) - r] += 1
        if 2 in (G.degree(a), G.degree(b)):
            # An unchanged endpoint-degree multiset plus two new (2,2)
            # edges certifies Delta R = 2/sqrt(4) = 1 exactly.
            pair = lambda i, j: tuple(sorted((i, j)))
            delta = Counter([pair(G.degree(a), 2), (2, 2), pair(2, G.degree(b))])
            delta.subtract([pair(G.degree(a), G.degree(b))])
            assert +delta == Counter({(2, 2): 2}) and not -delta
            degree_two_cases += 1
print("Atlas radius changes:", sorted(changes.items()), "degree-two cases:", degree_two_cases)

# Whole-core screen: put x_d=1/sqrt(2)-1/sqrt(d). A direct core
# edge contributes (x_d-x_e)^2 <= x_d^2+x_e^2 to S; a subdivided
# one contributes exactly x_d^2+x_e^2, including both ends of a loop.
# Thus S <= B = sum_d multiplicity(d)*(1+d/2-sqrt(2*d)).
def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

Q = 10**12
for k in range(2, 7):
    count = excluded = 0
    best = None
    for p in partitions(2*k-2):
        ds = tuple(i+2 for i in p)
        upper = sum((d+2)*Q//2 - isqrt(2*d*Q*Q) for d in ds)
        lower = upper - len(ds)
        count += 1
        excluded += upper <= max(ds)*Q
        if best is None or upper - max(ds)*Q > best[0]:
            best = (upper-max(ds)*Q, lower-max(ds)*Q, ds)
    print("rank", k, "degree profiles", count, "excluded", excluded,
          "largest upper bound on B-Delta", (best[0], Q), "profile", best[2])
    assert count == excluded
```
