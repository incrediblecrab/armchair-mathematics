```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp

def clique_search(q, limit):
    edges = list(combinations(range(q), 2))
    u, v = map(np.array, zip(*edges))
    m, d = len(edges), q - 1
    best = {}
    total = limit**m
    for start in range(0, total, 2048):
        ids = np.arange(start, min(start + 2048, total), dtype=np.int64)
        T = ((ids[:, None] // (limit**np.arange(m))) % limit + 1).astype(np.int32)
        B = len(T)
        D = np.zeros((B, q, q), dtype=np.int32)
        D[:, u, v] = D[:, v, u] = T
        for k in range(q):
            D = np.minimum(D, D[:, :, k, None] + D[:, None, k, :])
        rad = np.full(B, m * limit + 1, dtype=np.int32)
        for i, (a, b) in enumerate(edges):
            t = T[:, i]
            for x in range(limit + 1):
                h = np.minimum(x + D[:, a, :], (t - x)[:, None] + D[:, b, :])
                twice = h[:, u] + h[:, v] + T
                # Replace the center's own segment by its two pieces.
                twice[:, i] = np.maximum(x + h[:, a], t - x + h[:, b])
                ecc = twice.max(axis=1) // 2
                np.minimum(rad, ecc, out=rad, where=(x <= t))
        n = q + T.sum(axis=1) - m
        slack = n - 2 * rad
        j = (T > 1).sum(axis=1)
        for k in np.unique(j):
            rows = np.flatnonzero(j == k)
            z = rows[np.argmin(slack[rows])]
            key = int(k)
            if key not in best or slack[z] < best[key][0]:
                best[key] = (int(slack[z]), tuple(map(int, T[z])), int(rad[z]))
    delta = (1/sp.sqrt(2) - 1/sp.sqrt(d))**2
    margins = {k: sp.expand(sp.Rational(s, 2) - k*delta)
               for k, (s, _, _) in best.items()}
    win = min(margins, key=margins.get)
    s, lengths, radius = best[win]
    # Independent check on the expanded, unweighted minimizing graph.
    G = nx.Graph()
    p = q
    for (a, b), t in zip(edges, lengths):
        nx.add_path(G, [a, *range(p, p+t-1), b])
        p += t-1
    ec = Counter(nx.eccentricity(G).values())
    types = Counter(tuple(sorted((G.degree[a], G.degree[b]))) for a, b in G.edges())
    R = sum(c/sp.sqrt(a*b) for (a, b), c in types.items())
    assert min(ec) == radius and sp.simplify(R-radius-margins[win]) == 0
    print("q, length cap, labeled assignments:", q, limit, total)
    print("minimum n-2rad by number of subdivided edges:",
          [best[k][0] for k in range(m+1)])
    print("minimum R-rad:", margins[win], "lex-edge lengths:", lengths,
          "radius:", radius, "eccentricity histogram:", dict(ec),
          "degree-pair counts:", dict(types), flush=True)

for q, limit in [(4, 8), (5, 3), (6, 2)]:
    clique_search(q, limit)
```
