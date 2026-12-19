```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx
import sympy as sp

def edge_products(G, degrees):
    return Counter(degrees[x] * degrees[y] for x, y in G.edges())

def experiment(B, u, v, L, s):
    G = B.copy()
    a = max(B) + 1
    nx.add_path(G, [u, *range(a, a + L - 1), v])
    d = dict(G.degree())
    actual = edge_products(G, d)
    predicted = edge_products(B, d)
    predicted.update([2 * d[u], 2 * d[v]])
    predicted[4] += L - 2
    assert actual == predicted
    r = nx.radius(G)
    assert r == (L + s) // 2, (u, v, L, s, r)
    # Exact coefficients of 1/sqrt(p) in R - (L+s)/2.
    actual[4] -= L + s
    slack = tuple(sorted((p, c) for p, c in actual.items() if c))
    return r, slack, all(z == 2 for z in d.values())

@lru_cache(None)
def radical(sig):
    return sp.simplify(sum((c / sp.sqrt(p) for p, c in sig), sp.S.Zero))

scale = 10**24
@lru_cache(None)
def weight_bounds(p):
    lo = isqrt(scale**2 // p)
    return lo, lo + int(p * lo**2 != scale**2)

@lru_cache(None)
def bounds(sig):
    lo = hi = 0
    for p, c in sig:
        a, b = weight_bounds(p)
        lo += min(c*a, c*b)
        hi += max(c*a, c*b)
    return lo, hi

# One representative of each connected core through order 7, all terminal
# pairs, and the first admissible return length of each parity.
records = defaultdict(dict)
cores = pairs = 0
for B in nx.graph_atlas_g():
    if len(B) < 2 or not nx.is_connected(B):
        continue
    cores += 1
    dist = dict(nx.all_pairs_shortest_path_length(B))
    ecc = {x: max(row.values()) for x, row in dist.items()}
    for x, y in combinations(B, 2):
        pairs += 1
        u, v = sorted((x, y), key=lambda z: (ecc[z], z))
        s = dist[u][v]
        L0 = max(2, s, 2 * ecc[u] - s)
        for L in (L0, L0 + 1):
            r, sig, cycle = experiment(B, u, v, L, s)
            group = records[cycle, (L+s) % 2]
            if sig not in group:
                group[sig] = [0, (sorted(B.edges()), u, v, L, s, r)]
            group[sig][0] += 1

print("atlas cores, terminal pairs, augmented graphs:", cores, pairs, 2*pairs)
for (cycle, parity), group in sorted(records.items()):
    # Discard only scores whose rigorous lower bound exceeds an attained
    # upper bound; resolve any overlapping finalists algebraically.
    cutoff = min(bounds(sig)[1] for sig in group)
    finalists = [sig for sig in group if bounds(sig)[0] <= cutoff]
    best = min(radical(sig) for sig in finalists)
    winners = [sig for sig in finalists if sp.simplify(radical(sig)-best) == 0]
    assert best >= 0
    print("cycle:", cycle, "perimeter parity:", parity,
          "cases:", sum(row[0] for row in group.values()),
          "min R-r+1:", best + 1 + sp.Rational(parity, 2),
          "attainments:", sum(group[sig][0] for sig in winners),
          "witness (core edges,u,v,L,s,r):", group[winners[0]][1])

# A core beyond the atlas: a hub joins all h odd sites of the path 0..2h.
# Compare the apparent saving on that path with the actual radius margin.
for h in (9, 10, 32, 100):
    B = nx.path_graph(2*h + 1)
    B.add_edges_from((2*h + 1, j) for j in range(1, 2*h, 2))
    u, v = 0, 2*h
    s = nx.shortest_path_length(B, u, v)
    for L in (2*h, 2*h + 1):
        r, sig, _ = experiment(B, u, v, L, s)
        R = radical(sig) + sp.Rational(L+s, 2)
        print("hub h,L,s,r:", (h, L, s, r), "R:", R,
              "saving versus unshortened cycle:", sp.Rational(L+2*h, 2)-R,
              "actual R-r+1:", R-r+1)
```
