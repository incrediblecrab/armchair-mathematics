```python
from itertools import product
from collections import Counter

# Independent exhaustive counts on two shortest representatives that need
# opposite pole choices. No transfer, tip normalization, or SAT encoding.
def make_graph(n, edges, marked_triangles):
    adj = [set() for _ in range(n)]
    def edge(u, v):
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    for u, v in edges:
        edge(u, v)
    for tri in marked_triangles:
        assert all(v in adj[u] for u in tri for v in tri if u != v)
        tip = len(adj)
        adj.append(set())
        for u in tri:
            edge(tip, u)
    return tuple(tuple(sorted(ns)) for ns in adj)

# Vertex order P,Q,s0,s1,s2,x, followed by tips in the listed order.
control = make_graph(
    6, [(p,s) for p in (0,1) for s in (2,3,4,5)] + [(0,1),(2,5),(5,3)],
    [(0,2,5),(1,2,5),(0,5,3),(1,5,3)]
)
# Vertex order P,Q,s0,s1,s2, followed by the four tips.
equal_only = make_graph(
    5, [(p,s) for p in (0,1) for s in (2,3,4)] + [(2,3),(3,4),(4,2)],
    [(0,2,3),(1,3,4),(0,4,2),(1,4,2)]
)

for name, adj in [("V33,H0,H0", control), ("V1,V2,V3", equal_only)]:
    counts = Counter()
    witnesses = {}
    for q in (0,1):
        for suffix in product(range(4), repeat=len(adj)-2):
            c = (0,q) + suffix
            masks = tuple(sum(1<<j for j in {c[u] for u in ns}) for ns in adj)
            if all(m.bit_count() >= min(3,len(ns)) for m,ns in zip(masks,adj)):
                counts[q] += 1
                witnesses.setdefault(q,(c,masks))
    print(name, "numbers with fixed poles (0,0) and (0,1):", (counts[0],counts[1]))
    print("first witnesses (colors, exact open-neighbor masks):", witnesses)
    print("number of all labeled four-color maps satisfying the conjecture:",
          4*counts[0]+12*counts[1])
```
