```python
from collections import Counter
from itertools import combinations
from math import isqrt
import networkx as nx
import sympy as sp

S = 10**16
rows = []
compact = {}
placements = 0

for n in range(4, 15):  # cycle order, before adding hubs
    for k in range(3, n):
        for rest in combinations(range(1, n), k - 1):
            sites = (0,) + rest
            gaps = tuple(b - a for a, b in zip(sites, sites[1:] + (n,)))
            if any(t[i:] + t[:i] < gaps
                   for t in (gaps, gaps[::-1]) for i in range(k)):
                continue  # one representative per rotation/reflection
            placements += 1
            L = max(gaps)
            for h in (1, 2, 3, 7, 12):
                G = nx.cycle_graph(n)
                G.add_edges_from((u, v) for u in range(n, n + h) for v in sites)
                ecc = nx.eccentricity(G)
                rad = min(ecc.values())
                products = Counter(G.degree[u] * G.degree[v] for u, v in G.edges)
                d = h + 2
                predicted = Counter({k * d: h * k})
                for g in gaps:
                    if g == 1:
                        predicted[d * d] += 1
                    else:
                        predicted[2 * d] += 2
                        predicted[4] += g - 2
                assert products == +predicted, (h, gaps, products, predicted)
                assert rad == ecc[n] == 1 + L // 2, (h, gaps, ecc)

                # Integer bounds lo/S <= R-rad <= hi/S, directly from the edges.
                lo = sum(c * isqrt(S*S // p) for p, c in products.items()) - S * rad
                hi = lo + G.number_of_edges()
                key = (k, h, L)
                is_compact = gaps.count(1) == k - 1
                rows.append((key, gaps, lo, hi, is_compact, rad, products))
                if is_compact:
                    compact[key] = hi

assert all(lo > 0 for _, _, lo, _, _, _, _ in rows)
assert all(is_compact or lo > compact[key]
           for key, _, lo, _, is_compact, _, _ in rows)
best_hi = min(row[3] for row in rows)
closest = [row for row in rows if row[2] <= best_hi]
exact = {sp.simplify(sum(c / sp.sqrt(p) for p, c in prods.items()) - rad)
         for _, _, _, _, _, rad, prods in closest}
assert len(exact) == 1
print("Placements:", placements, "graphs:", len(rows), "fixed-(k,h,L) groups:", len(compact))
print("All radii, edge sums, strict signs and fixed-parameter minima verified.")
print("Exact minimum margin:", exact.pop())
print("All minimizers (k,h,L; gaps):", [(r[0], r[1]) for r in closest])
r = closest[0]
print("First minimizer: radius", r[5], "degree-product multiplicities", dict(r[6]))
```
