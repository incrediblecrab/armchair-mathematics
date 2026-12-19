```python
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

# Test a dimension-independent obstruction: delete all edges of one expanded
# cube coordinate. Each half should retain a geodesic of length D-1, while
# the average R of the deleted graphs should be at most the original R.
def histogram(G):
    deg = dict(G.degree())
    return Counter(deg[u] * deg[v] for u, v in G.edges())

def radical(c):
    return sum((n / sp.sqrt(q) for q, n in c.items()), sp.Integer(0))

def check(h, k):
    d = (h + 1) * k
    full = (1 << d) - 1
    p = tuple(a + j for a in range(0, d, h + 1)
              for j in (0, *range(2, h + 1), 1))
    edges = [set() for _ in p]
    order = tuple(range(d))
    for _ in range(h):
        x = 0
        for i in order:
            y = x | (1 << i)
            edges[i].update((x, full ^ y))
            x = y
        order = tuple(p[i] for i in order)

    G0 = nx.Graph()
    for i, lows in enumerate(edges):
        G0.add_edges_from((x, x | (1 << i)) for x in lows)
    L = []
    increments = Counter()
    for i, lows in enumerate(edges):
        change = Counter({1: -1})
        for x in lows:
            a, b = G0.degree(x), G0.degree(x | (1 << i))
            change[a*b] -= 1
            change[2*a] += 1
            change[2*b] += 1
        val = radical(change)
        assert val.is_negative is not None
        L.append(2 if val.is_negative else 1)
        increments[str(val)] += 1
    assert [i for i in range(d) if L[i] == 2] == list(range(0, d, h+1))

    D = sum(L)
    bits = []
    offset = 0
    for length in L:
        bits.append(tuple(1 << j for j in range(offset, offset + length)))
        offset += length
    masks = [sum(b) for b in bits]
    def expand(x):
        return sum(m for i, m in enumerate(masks) if (x >> i) & 1)

    G = nx.Graph()
    for i, lows in enumerate(edges):
        for x in lows:
            u = expand(x)
            mate = full ^ (x | (1 << i))
            for bit in (bits[i] if x < mate else reversed(bits[i])):
                G.add_edge(u, u ^ bit)
                u ^= bit
    top = (1 << D) - 1
    assert nx.is_connected(G) and all((v ^ top) in G for v in G)
    assert set(nx.eccentricity(G).values()) == {D}
    hist = histogram(G)
    R = radical(hist)
    cutsum = Counter()
    for i in range(D):
        bit = 1 << i
        cut = [(u, v) for u, v in G.edges() if (u ^ v) == bit]
        H = G.copy()
        H.remove_edges_from(cut)
        assert nx.number_connected_components(H) == 2
        u, v = cut[0]
        for x, y in ((u, v ^ top), (v, u ^ top)):
            assert nx.shortest_path_length(H, x, y) == D-1
        cutsum.update(histogram(H))
    gap = Counter({q: D*n for q, n in hist.items()})
    gap.subtract(cutsum)
    # Exact rational lower bound on D*R - sum_i R(G minus color i).
    S = 1 << 100
    lower = sum(n*(isqrt(S*S // q) + (n < 0)) for q, n in gap.items())
    assert lower >= 0 or radical(gap) == 0
    print("h,k =", (h,k), "d,s =", (d,h), "doubled (1-based) =",
          [i+1 for i in range(d) if L[i] == 2])
    print("  exact increments and multiplicities:", dict(increments))
    print("  n,m,Delta,rad =", (len(G), G.number_of_edges(), max(dict(G.degree()).values()), D))
    print("  degree-product histogram =", dict(sorted(hist.items())),
          "R =", R, "1+R-rad =", 1+R-D)
    print("  D*R - sum_i R(G minus color i) =", radical(gap))

for h, k in [(2, 2), (3, 4), (9, 3)]:
    check(h, k)
```
