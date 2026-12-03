```python
import itertools
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
import networkx as nx
import numpy as np
import sympy as sp

# Independent audit of the earlier cutoff 5, without assuming the new local lemma.
# Keep disconnected and triple-free parents. All rejection tests use integers
# or outward rational intervals; an unresolved cutoff comparison keeps the graph.
x = sp.Symbol("x")
h = 32

def variations(a):
    signs = [v > 0 for v in a if v]
    return sum(i != j for i, j in zip(signs, signs[1:]))

@lru_cache(None)
def screen(p):
    n = len(p) - 1
    nz = next(i for i, v in enumerate(reversed(p)) if v)
    if nz + variations(p) > 3:
        return None
    if n < 3:
        return (None, False)
    scaled = [c*h**i for i, c in enumerate(p)]

    @lru_cache(None)
    def above(k):
        # Taylor-shift h^n p(y/h) by k. Descartes is exact for real-rooted p.
        c = scaled.copy()
        for i in range(n):
            for j in range(1, n-i+1):
                c[j] += k*c[j-1]
        return variations(c)

    def root_upper(i):
        lo, hi = -n*h, n*h
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= i:
                lo = mid
            else:
                hi = mid
        return hi

    # E = n+2m-(lambda_1+1)^2-(lambda_2+1)^2 and lambda_2 >= -1.
    u, v = root_upper(1), root_upper(2)
    if (n-2*p[2])*h*h - (u+h)**2 - (v+h)**2 >= 5*h*h:
        return None

    poly = sp.Poly.from_list(list(p), gens=x)
    roots = [(Q(a), Q(b)) for (a,b), m in poly.intervals(eps=sp.Rational(1,8192))
             for _ in range(m)][::-1]
    low = sum(max(a+1, -b-1, 0)**2 for a,b in roots[2:]) + max(roots[2][0],0)**2
    if low >= 5:
        return None
    high = sum(max(abs(a+1), abs(b+1))**2 for a,b in roots[2:]) + max(roots[2][1],0)**2
    delta = Q(-1,4)
    for a,b in roots[2:]:
        if b <= -1:
            delta += b*(b+1)
        elif a >= 0:
            delta += a*(a+1)
        else:
            delta -= Q(1,4)
    return delta, high >= 5

def extension_polys(G, p, V):
    # det(xI-A_new) = x*p - v^T adj(xI-A_parent) v for each new neighborhood v.
    n = len(G)
    A = np.asarray(nx.to_numpy_array(G, nodelist=range(n), dtype=int), dtype=object)
    I = np.eye(n, dtype=object)
    B = I
    C = np.tile(np.asarray((*p,0), dtype=object), (len(V),1))
    for j in range(n):
        C[:,j+2] -= ((V @ B)*V).sum(axis=1)
        if j+1 < n:
            B = A @ B + p[j+1]*I
    return C

parents = [(nx.empty_graph(1), (1,0))]
for n in range(1,12):
    if not parents:
        break
    V = np.array([[(mask >> i)&1 for i in range(n)] for mask in range(1<<n)], dtype=object)
    children = []
    buckets = defaultdict(list)
    triples, ambiguous, tested = 0, 0, 0
    worst = None
    for G,p in parents:
        C = extension_polys(G,p,V)
        twin_masks = {(1<<i) | sum(1<<j for j in G[i]) for i in G}
        for mask in range(1<<n):
            if mask in twin_masks:
                continue
            tested += 1
            q = tuple(map(int,C[mask]))
            result = screen(q)
            if result is None:
                continue
            H = G.copy()
            H.add_node(n)
            H.add_edges_from((i,n) for i in range(n) if mask>>i & 1)
            key = q, tuple(sorted(d for _,d in H.degree()))
            if any(nx.is_isomorphic(H,K) for K in buckets[key]):
                continue
            buckets[key].append(H)
            children.append((H,q))
            bound, uncertain = result
            ambiguous += uncertain
            if nx.is_connected(H) and any(
                not (H.has_edge(i,j) or H.has_edge(i,k) or H.has_edge(j,k))
                for i,j,k in itertools.combinations(H,3)
            ):
                triples += 1
                if worst is None or bound < worst[0]:
                    worst = bound, nx.to_graph6_bytes(H,header=False).strip(), q
                assert bound > 0, (n+1,worst)
    print("order",n+1,"reduced extensions",tested,"retained",len(children),
          "straddle cutoff",ambiguous,"connected triple cores",triples,
          "worst (floor(256*uniform DeltaLB), graph6, charpoly)",
          None if worst is None else ((256*worst[0])//1,*worst[1:]), flush=True)
    parents = children
    screen.cache_clear()
assert not parents
```
