```python
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

def measure(D, d, T):
    G = nx.Graph()
    nx.add_path(G, [0, *range(2, 2*T + 1), 1])
    v = 2*T + 1
    for _ in range(d - 1):
        nx.add_path(G, [0, v, 1])
        v += 1
    G.add_edges_from((0, w) for w in range(v, v + D - d))
    r = min(nx.eccentricity(G).values())
    products = Counter(G.degree[u] * G.degree[w] for u, w in G.edges)
    R = sum(c / sp.sqrt(p) for p, c in products.items())
    return r, products, sp.expand(R - r)

cases = {(D, d, T) for D in range(2, 21)
         for d in range(2, D + 1) for T in (1, 2, 7)}
# Probe k = 2 sqrt(D) and k = 3 sqrt(D), with k = d - 1.
cases.update((q*q, a*q + 1, 13) for q in (4, 8, 16) for a in (2, 3))
examples = {(2, 2, 7), (3, 2, 7), (9, 9, 2), (256, 49, 13)}
zero, positive = [], 0
scale = 1 << 40
for D, d, T in sorted(cases):
    r, products, gap = measure(D, d, T)
    predicted = (D - d) / sp.sqrt(D) + d / sp.sqrt(2*D) + sp.sqrt(2*d)/2 - 2
    assert r == T + 1 and sp.expand(gap - predicted) == 0, (D, d, T)
    if gap == 0:
        zero.append((D, d, T))
    else:
        # Integer lower bound on scale * R, directly from the edge products.
        lower = sum(c * isqrt(scale**2 // p) for p, c in products.items())
        assert lower > scale * r, (D, d, T, gap)
        positive += 1
    if (D, d, T) in examples:
        print((D, d, T), "radius:", r, "edge product:count:", dict(sorted(products.items())),
              "exact gap:", gap)
print("Graphs:", len(cases), "strictly positive:", positive, "zero cases:", zero)

# Check a sign certificate for unbounded parameters: x = sqrt(D), y = sqrt(d).
x, y = sp.symbols("x y", positive=True)
a = 1 - 1/sp.sqrt(2)
gap = x - a*y**2/x + y/sp.sqrt(2) - 2
certificate = sp.sqrt(2)*y - 2 + (x-y)*(1 + a*y/x)
print("Gap minus certificate:", sp.simplify(gap - certificate))
```
