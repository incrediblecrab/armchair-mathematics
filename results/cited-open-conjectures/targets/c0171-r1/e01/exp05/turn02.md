```python
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

def degree_products(G):
    return Counter(G.degree[u] * G.degree[v] for u, v in G.edges)

def check(d, b, H):
    n = 1 << d
    gray = [i ^ (i >> 1) for i in range(n)]
    index = {x: i for i, x in enumerate(gray)}
    G = nx.cycle_graph(n)
    for h in H:
        for j in range(d):
            v = index[gray[h] ^ (1 << j)]
            if v <= b:
                G.add_edge(h, v)

    s = nx.shortest_path_length(G.subgraph(range(b + 1)), 0, b)
    radius = min(max(nx.single_source_shortest_path_length(G, u).values())
                 for u in G)
    assert 2 * radius == n - b + s
    products = degree_products(G)
    R = sum(sp.Integer(k) / sp.sqrt(p) for p, k in products.items())

    # Cut the untouched rim and check the exact change in R and leaf distance.
    cut = G.copy()
    x, y = b + 2, b + 3
    cut.remove_edge(x, y)
    delta = degree_products(cut)
    delta.subtract(products)
    assert {p: k for p, k in delta.items() if k} == {2: 2, 4: -3}
    leaf_distance = nx.shortest_path_length(cut, x, y)
    assert leaf_distance == n - b + s - 1

    scale = 10**18
    lower_R = upper_R = 0
    for p, k in products.items():
        t = isqrt(scale**2 // p)
        lower_R += k * t
        upper_R += k * (t + int(p*t*t != scale**2))
    den = scale * (b - s)
    lo = (10**9 * (n*scale - 2*upper_R)) // den
    hi = -((-10**9 * (n*scale - 2*lower_R)) // den)
    assert hi < 10**9
    print("d, b, |H|, chords, s, radius, cut leaf distance:",
          d, b, len(H), G.number_of_edges() - n, s, radius, leaf_distance)
    print("Exact R =", R)
    print("Certified: ", lo, "<= 10^9 Q/(b-s) <=", hi)
    print("Cut R minus original R = sqrt(2) - 3/2")

check(7, 31, (0, 2, 8, 10, 16, 18, 24, 26))
check(12, 1023, range(0, 1024, 6))
```
