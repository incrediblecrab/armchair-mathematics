```python
from itertools import combinations_with_replacement
from functools import lru_cache
import networkx as nx
import sympy as sp

x = sp.Symbol("x")
eps = sp.Rational(1, 10**12)

@lru_cache(None)
def spectrum(coeffs):
    P = sp.Poly.from_list(coeffs, gens=x)
    roots = P.intervals(eps=eps)
    assert sum(m for _, m in roots) == P.degree()
    slo = shi = 0
    for (a, b), m in roots:
        slo += m * min(b, 0)**2
        shi += m * min(a, 0)**2
    return roots[-1][0], (slo, shi)

def spec(M):
    return spectrum(tuple(M.charpoly(x).all_coeffs()))

print("Connected four-vertex residual obstructions:")
for G in nx.graph_atlas_g():
    if len(G) != 4 or not nx.is_connected(G):
        continue
    M = sp.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
    _, (lo, hi) = spec(M)
    print(sorted(dict(G.degree()).values()), sp.factor(M.charpoly(x).as_expr()),
          "floor(1000*s-) =", int(1000*lo), "s- >= 3:", lo >= 3)
    assert lo >= 3

C = sp.ones(4) - sp.eye(4)
M = C.row_join(sp.eye(4)).col_join(sp.eye(4).row_join(C))
print("4x4 permutation cross pattern:", sp.factor(M.charpoly(x).as_expr()), spec(M)[1])
M = sp.Matrix(nx.to_numpy_array(nx.cycle_graph(5), dtype=int).tolist())
print("C5:", sp.factor(M.charpoly(x).as_expr()))

# A sign support with clique number k as in the proposed reduction has
# rho < k and s- < t+1 < k+1. These upper bounds hold on every induced
# extension of its K_k. Exhaust all connected extensions by one/two vertices,
# grouping clique vertices by their identical attachment masks.
def compositions(n, parts):
    for cuts in combinations_with_replacement(range(n+1), parts-1):
        a = (0,) + cuts + (n,)
        yield tuple(b-c for c,b in zip(a,a[1:]))

def extensions(k, r):
    for counts in compositions(k, 1 << r):
        if r == 2 and counts[1] > counts[2]:
            continue
        masks = [u for u,c in enumerate(counts) if c]
        for e in range(1 + (r == 2)):
            seen = [any(u & (1 << j) for u in masks) for j in range(r)]
            if not (all(seen) or (e and any(seen))):
                continue
            h = len(masks)
            Q = sp.zeros(h+r)
            for i,u in enumerate(masks):
                for l,v in enumerate(masks):
                    Q[i,l] = counts[v] - int(i == l)
                for j in range(r):
                    if u & (1 << j):
                        Q[i,h+j], Q[h+j,i] = 1, counts[u]
            if e:
                Q[h,h+1] = Q[h+1,h] = 1
            (a,b),(lo,hi) = spec(Q)
            yield counts,e,(a,b),(lo+k-h,hi+k-h)

for k in range(2, 9):
    for r in (1, 2):
        total = 0
        live = []
        unresolved = []
        for counts,e,(a,b),(lo,hi) in extensions(k,r):
            total += 1
            if a >= k or lo >= k+1:
                continue
            if b >= k or hi >= k+1:
                unresolved.append((counts,e))
                continue
            # If this is the entire sign support, t <= rho also applies.
            live.append((counts,e,"whole excluded" if lo >= b+1 else
                         "whole survives" if hi < a+1 else "whole unresolved"))
        print("k,r =", (k,r), "orbits", total, "local survivors", len(live),
              "interval undecided", unresolved)
        if k <= 6 or r == 1:
            print(live)
```
