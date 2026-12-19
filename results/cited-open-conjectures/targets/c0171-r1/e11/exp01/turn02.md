```python
from collections import Counter
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import isqrt
import networkx as nx
import sympy as sp

S = 10**9

@lru_cache(None)
def weight(p):
    t = isqrt(S*S // p)
    return t, t + (p*t*t != S*S)

def sign(h):
    lo = hi = 0
    for p, k in h.items():
        a, b = weight(p)
        lo += k * (a if k >= 0 else b)
        hi += k * (b if k >= 0 else a)
    if lo > 0 or hi < 0:
        return 1 if lo > 0 else -1
    return int(sp.sign(sp.simplify(sum(k/sp.sqrt(p) for p, k in h.items()))))

def measure(A, omit=-1):
    V = [x for x in range(len(A)) if x != omit]
    d = {x: len(A[x]) - (omit in A[x]) for x in V}
    h = Counter(d[x]*d[y] for x in V for y in A[x] if y != omit and x < y)
    ecc = {}
    for x in V:
        seen = {x: 0}
        queue = [x]
        for y in queue:
            for z in A[y]:
                if z != omit and z not in seen:
                    seen[z] = seen[y]+1
                    queue.append(z)
        assert len(queue) == len(V)
        ecc[x] = seen[queue[-1]]
    path_even = len(V)%2 == 0 and sum(i == 1 for i in d.values()) == 2 and max(d.values()) <= 2
    return h, ecc, path_even

def cases():
    for B in nx.graph_atlas_g():
        n = len(B)
        if 3 <= n <= 6 and nx.is_biconnected(B):
            yield "atlas", B, product(range(3), repeat=n)
    for d in (5, 6, 7):
        B = nx.complete_bipartite_graph(2, d)
        yield "K2d", B, ((0, 0)+p for p in combinations_with_replacement(range(3), d))
        B = nx.path_graph(d)
        B.add_edges_from((d, x) for x in range(d))
        yield "fan", B, ((a,)+(0,)*(d-2)+(b,0) for a,b in product(range(3), repeat=2))

totals = Counter()
by_degree = Counter()
examples = {}
for group, B, profiles in cases():
    n = len(B)
    for L in profiles:
        boundary = [v for v in B if L[v] == 0 and any(L[x] for x in B[v])]
        if not boundary:
            continue
        A = [set(B[x]) for x in range(n)]
        for x, length in enumerate(L):
            y = x
            for _ in range(length):
                z = len(A)
                A.append({y})
                A[y].add(z)
                y = z
        h, ecc, _ = measure(A)
        r = min(ecc.values())
        if r < 3:
            continue
        desc = (sorted(B.edges()), L)
        totals[group, "graphs"] += 1
        assert all(x < n for x,e in ecc.items() if e == r), desc
        margin = h.copy()
        margin[1] -= r
        assert sign(margin) >= 0, (desc, h, r)
        first_pass_done = all(len(A[x]) >= 5 for x in boundary)
        for v in boundary:
            d = len(A[v])
            triangles = [(x,y) for x in A[v] for y in A[v] & A[x] if x < y]
            assert not any(len(A[x]) == len(A[y]) == 2 for x,y in triangles), (desc, v)
            totals[group, "triangle_deletions"] += bool(triangles)
            hv, ev, even = measure(A, v)
            rv = min(ev.values())
            assert rv >= r, (desc, v, r, rv)
            totals[group, "radius_checks"] += 1
            if even:
                totals[group, "even_path_remnants"] += 1
                assert sign(margin) > 0, (desc, v, h, r)
            if d <= 4 or (first_pass_done and d <= 7):
                delta = h.copy()
                delta.subtract(hv)
                assert sign(delta) > 0, (desc, v, h, hv)
                by_degree[group, d] += 1
            if (n == 3 and even) or (group == "K2d" and d == 7 and L == (0,0,1,1,1,1,1,1,2)):
                examples[group, n] = (desc, v, r, rv, dict(sorted(h.items())), dict(sorted(hv.items())))

for g in ("atlas", "K2d", "fan"):
    print(g, {k:v for (group,k),v in totals.items() if group == g})
    print("  qualified strict R decreases by degree:",
          {d:by_degree[g,d] for d in range(2,8)})
for key, data in examples.items():
    print("EXACT EXAMPLE: block edges, arm lengths; deleted vertex; radii; degree-product histograms", key, data)
```
