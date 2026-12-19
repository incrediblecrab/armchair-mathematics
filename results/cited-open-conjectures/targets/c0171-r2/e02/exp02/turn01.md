```python
from collections import Counter
from math import isqrt
import networkx as nx
import numpy as np
import sympy as sp

S = 10**13
# W[h]/S <= 1/sqrt(h) < (W[h]+1)/S, using only integer arithmetic.
W = np.array([0] + [isqrt(S*S // h) for h in range(1, 577)], dtype=np.int64)
P = np.arange(1, 13, dtype=np.int64)[:, None]
Q = P.T
records = {"uncloned": [], "one-site": [], "two-site": []}
min_step = S * 100
total_marks = 0

for n in range(7, 14):
    trees = marks = 0
    for U in nx.nonisomorphic_trees(n):
        trees += 1
        edges = tuple(U.edges())
        deg = dict(U.degree())
        pairs = [(u, v) for u, v in edges if min(deg[u], deg[v]) >= 3]
        if not pairs:
            continue
        ecc = nx.eccentricity(U)
        D = max(ecc.values())
        r = D + 1
        for end in (x for x in U if ecc[x] == D):
            k = deg.copy()
            k[end] += 1
            for u, v in pairs:
                marks += 1
                b = {u: P, v: Q}
                lo = np.full((12, 12), int(W[2]) - r*S, dtype=np.int64)
                for i, j in edges:
                    a, c = b.get(i, 1), b.get(j, 1)
                    h = a + c  # degree of the subdivision vertex
                    lo += a*W[k[i]*h] + c*W[k[j]*h]

                # Each edge of T gives at most 12 expanded edges since u,v
                # are nonadjacent in T. Thus lo <= S*(R-r) < lo+err.
                err = 12*(2*n - 1)
                step = min(int(np.diff(lo, axis=i).min()) for i in (0, 1)) - err
                min_step = min(min_step, step)
                assert step > 0, (edges, end, u, v, "inspect nonmonotone grid")
                for tag, p, q in (("uncloned", 1, 1), ("one-site", 2, 1),
                                  ("one-site", 1, 2), ("two-site", 2, 2)):
                    records[tag].append((int(lo[p-1, q-1]), edges, end, u, v, p, q, r))
    total_marks += marks
    print(f"n={n}: trees={trees}, marked choices={marks}, two-site cases={121*marks}")

def histogram(row):
    _, edges, end, u, v, p, q, _ = row
    k = Counter(x for edge in edges for x in edge)
    k[end] += 1
    b = {u: p, v: q}
    hist = Counter({(1, 2): 1})  # extension edge
    for i, j in edges:
        a, c = b.get(i, 1), b.get(j, 1)
        for x, mult in ((i, a), (j, c)):
            hist[tuple(sorted((k[x], a+c)))] += mult
    return hist

print("Total two-site cases:", 121*total_marks)
print("Every one-step increase in R-rad is at least", sp.Rational(min_step, S))
for tag, rows in records.items():
    low = min(row[0] for row in rows)
    # Any row above low+300 is strictly worse than the row attaining low.
    candidates = {}
    for row in rows:
        if row[0] <= low + 300:
            hist = histogram(row)
            gap = sp.expand(sum(c/sp.sqrt(i*j) for (i, j), c in hist.items()) - row[-1])
            candidates.setdefault(gap, (row, hist))

    # Equal radical sums have been combined; separate distinct sums exactly.
    scale = S
    while len(candidates) > 1:
        scale *= 10**4
        bounds = {g: sum(c*isqrt(scale*scale // (i*j)) for (i, j), c in h.items())
                     - row[-1]*scale for g, (row, h) in candidates.items()}
        limit = min(bounds.values()) + 300
        candidates = {g: x for g, x in candidates.items() if bounds[g] <= limit}

    gap, (row, hist) = next(iter(candidates.items()))
    _, edges, end, u, v, p, q, r = row
    n = len(edges) + 1
    T = nx.Graph()
    for s, (i, j) in enumerate(edges, n):
        T.add_edges_from(((i, s), (s, j)))
    T.add_edge(end, 2*n-1)
    b = {u: p, v: q}
    G = nx.Graph()
    for i, j in T.edges():
        G.add_edges_from(((i, a), (j, c)) for a in range(b.get(i, 1))
                         for c in range(b.get(j, 1)))
    actual = Counter(tuple(sorted((G.degree(i), G.degree(j)))) for i, j in G.edges())
    assert actual == hist and nx.radius(G) == r
    print(f"{tag}: exact minimum gap={gap}; rad={r}; R={gap+r}")
    print("  U edges:", edges, "extended endpoint:", end, "(u,v,p,q):", (u,v,p,q))
    print("  edge-degree counts:", sorted(hist.items()))
```
