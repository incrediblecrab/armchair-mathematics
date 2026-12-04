```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import isqrt, lcm, prod
import networkx as nx
import sympy as sp

bags = [(len(g), tuple(g.edges())) for g in nx.graph_atlas_g() if 1 <= len(g) <= 4]
S = 10**12 * lcm(*range(1, 21))

@cache
def weight(p):
    q = isqrt(S*S // p)
    return q, q + (q*q*p != S*S)

@cache
def gap_sign(hist, radius):
    lo = sum(c * weight(p)[0] for p, c in hist) - S*radius
    hi = sum(c * weight(p)[1] for p, c in hist) - S*radius
    if lo > 0: return 1
    if hi < 0: return -1
    if lo == hi == 0: return 0
    return int(sp.sign(sum(c/sp.sqrt(p) for p, c in hist) - radius))

@cache
def join_data(a, cycle):
    n = len(a)
    joins = [(i, i+1) for i in range(n-1)] + ([(n-1, 0)] if cycle else [])
    t = [0]*n
    for i, j in joins:
        t[i] += a[j]
        t[j] += a[i]
    P2 = prod(Fraction(4*a[i]**2*a[j]**2, t[i]*t[j]) for i, j in joins)
    return joins, P2

for N, max_size in [(2, 4), (4, 3), (6, 2), (8, 2)]:
    choices = [bag for bag in bags if bag[0] <= max_size]
    for cycle in ([False] if N == 2 else [False, True]):
        counts, insufficient, rad_mismatch = Counter(), set(), Counter()
        for spec in product(choices, repeat=N):
            a = tuple(s for s, edges in spec)
            joins, P2 = join_data(a, cycle)
            if cycle:
                assert P2 >= 1
            elif max(a) > 1:
                # 8/3 < e < 11/4; these rational bounds suffice for this grid.
                if P2 <= Fraction(8, 3)**2: insufficient.add((a, P2))
                else: assert P2 > Fraction(11, 4)**2
            G = nx.Graph()
            layers, offset = [], 0
            for s, edges in spec:
                layer = range(offset, offset+s)
                layers.append(layer)
                G.add_nodes_from(layer)
                G.add_edges_from((offset+u, offset+v) for u, v in edges)
                offset += s
            for i, j in joins:
                G.add_edges_from(product(layers[i], layers[j]))
            r = nx.radius(G)
            hist = tuple(sorted(Counter(G.degree(u)*G.degree(v) for u, v in G.edges()).items()))
            sign = gap_sign(hist, r)
            even_path = len(G) % 2 == 0 and G.number_of_edges() == len(G)-1 and max(dict(G.degree()).values()) <= 2
            counts[("even path" if even_path else "other", sign)] += 1
            if r != N//2:
                rad_mismatch[r] += 1
            if sign < 0 and not even_path:
                print("COUNTEREXAMPLE:", spec, cycle, "radius", r, "degree-product histogram", hist)
        print("cycle" if cycle else "path", "N", N, "max bag", max_size,
              "counts by (class, sign(R-rad))", dict(counts),
              "radius mismatches by actual radius", dict(rad_mismatch))
        if insufficient:
            print("widened profiles with P <= e, exact (profile, P^2):", sorted(insufficient))
```
