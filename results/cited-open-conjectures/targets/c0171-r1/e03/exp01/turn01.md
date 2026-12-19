```python
from collections import Counter
from math import isqrt
import networkx as nx

# Two degree scales. The first piece is a subdivided k-cycle with one
# pendant at each original vertex. The second is K_{3,k}. Join a pendant
# to a degree-3 vertex of K_{3,k}; the joining edge touches neither hub set.
def build(k):
    G = nx.Graph()
    A = set(range(k))
    B = set(range(3*k, 3*k+3))
    for i in range(k):
        G.add_edges_from([(i, k+i), (k+i, (i+1) % k), (i, 2*k+i)])
    for u in B:
        G.add_edges_from((u, v) for v in range(3*k+3, 4*k+3))
    G.add_edge(2*k, 3*k+3)
    return G, A, B

def closed(G, H):
    return H.union(*(set(G[u]) for u in H)) if H else set()

def F(G, H):
    J = nx.Graph()
    J.add_nodes_from(H)
    J.add_edges_from((u, v) for u in H for v in G[u])
    return len(J)-len(H)-nx.number_connected_components(G.subgraph(H))-nx.number_connected_components(J)

S = 1 << 64
def q_interval(n, products):
    lo = hi = n*S
    for p, count in products.items():
        a = isqrt(S*S // p)
        b = a + int(a*a*p != S*S)
        lo -= 2*count*b
        hi -= 2*count*a
    return lo, hi

def products_formula(k):
    C = Counter()
    for p, m in [(6, 2*k+1), (3, k-1), (8, 1), (3*k, 3*(k-1)), (4*k, 3)]:
        C[p] += m
    return C

def compare(k):
    G, A, B = build(k)
    d = dict(G.degree())
    C = Counter(d[u]*d[v] for u, v in G.edges())
    assert C == products_formula(k)
    thresholds = {t: F(G, {v for v in G if d[v] >= t}) for t in sorted(set(d.values()) | {max(d.values())+1})}
    best = max(thresholds.values())
    assert closed(G, A).isdisjoint(closed(G, B))
    fa, fb, both = F(G, A), F(G, B), F(G, A|B)
    assert (fa, fb, both, best) == (k-1, k-4, fa+fb, k-2)
    lo, hi = q_interval(len(G), C)
    assert both*S >= hi
    print("k", k, "threshold F", thresholds, "local F", (fa, fb), "combined", both,
          "Q enclosure / 1000", (lo*1000//S, -(-hi*1000//S)),
          "all thresholds fail", lo > best*S)

# Locate the first failure of *all threshold choices*, not of the conjecture.
first = None
for k in range(5, 10001):
    lo, hi = q_interval(4*k+3, products_formula(k))
    if lo > (k-2)*S:
        first = k
        break
    assert hi <= (k-2)*S
assert first is not None
print("first threshold miss in the formula scan:", first)
for k in sorted({5, 64, first-1, first, 512, 2048}):
    compare(k)
print("exact edge-product multiplicities at first miss:", dict(products_formula(first)))
```
