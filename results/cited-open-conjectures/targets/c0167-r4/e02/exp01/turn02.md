```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
import networkx as nx
import sympy as s

x, h = s.symbols("x h")
k = 6 + h
Q = s.Rational

# Schur-complement test for lambda_min(K_k plus an r-neighbor vertex) < -y.
def schur(k, r, y):
    return s.expand((r - y*(y-1))*(k-1+y) - r*r)

for r, y in [(2, Q(26,15)), (k-1, Q(26,15)), (1, Q(23,15))]:
    f = s.Poly(schur(k, r, y), h)
    assert all(c > 0 for c in f.all_coeffs())
    print("r, y, cleared Schur certificate:", r, y, f.as_expr())
assert Q(26,15)**2 - 3 == Q(1,225)
assert Q(23,15)**2 - 2 - Q(1,3) == Q(4,225)
assert s.expand(k*(k-2)-4*(k-1)) == h*h+6*h+4

# Independent small-k enumeration: no graph atlas. Canonicalize the marked
# clique by sorting columns and the exterior by trying every permutation.
@lru_cache(None)
def root_margin(coeffs):
    p = s.Poly.from_list(coeffs, gens=x)
    roots = [ab for ab, m in p.intervals(eps=Q(1,10**12)) for _ in range(m)]
    return (sum(min(b,0)**2 for a,b in roots)-1-roots[-1][1],
            sum(min(a,0)**2 for a,b in roots)-1-roots[-1][0])

P = nx.path_graph(3)
D = nx.complete_graph(4)
D.remove_edge(0,1)
for k in range(2,6):
    seen, bad, positive = set(), [], []
    for v in range(1,k):
        pairs = list(combinations(range(v), 2))
        perms = list(permutations(range(v)))
        for b in range(min(len(pairs),k-2)+1):
            budget = k-1-b
            masks = [z for z in range(1<<v) if z.bit_count() <= budget]
            cols_list = [C for C in combinations_with_replacement(masks,k)
                         if 1 <= sum(z.bit_count() for z in C) <= budget]
            for B in combinations(pairs,b):
                for C in cols_list:
                    key = (v, min((
                        tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in B)),
                        tuple(sorted(sum(((z>>i)&1)<<p[i] for i in range(v))
                                     for z in C))) for p in perms))
                    if key in seen:
                        continue
                    G = nx.complete_graph(k)
                    G.add_nodes_from(range(k,k+v))
                    G.add_edges_from((k+i,k+j) for i,j in B)
                    G.add_edges_from((i,k+j) for i,z in enumerate(C)
                                     for j in range(v) if z>>j & 1)
                    if not nx.is_connected(G):
                        continue
                    seen.add(key)
                    A = s.Matrix(k+v,k+v,lambda i,j: int(G.has_edge(i,j)))
                    coeffs = tuple(A.charpoly(x).all_coeffs())
                    lo, hi = root_margin(coeffs)
                    if hi < 0:
                        assert nx.is_isomorphic(G,P) or nx.is_isomorphic(G,D)
                        bad.append((k+v, coeffs))
                    else:
                        assert lo > Q(1,50)
                        positive.append((lo,hi))
    print("k, canonical connected patterns, negative certificates:",
          k, len(seen), bad)
    if positive:
        print("minimum positive margin, enclosing millionths:",
              s.floor(10**6*min(a for a,b in positive)),
              s.ceiling(10**6*min(b for a,b in positive)))

# Pinching actually eliminates the exceptional nodal pairs without enumerating
# cross edges: it suffices that s^-(H)+s^-(J) >= 2 min(rho(H),rho(J))+1.
for G, rho, neg, j in [
        (P, s.sqrt(2), s.Integer(2), 1),
        (D, (1+s.sqrt(17))/2, (11-s.sqrt(17))/2, 2)]:
    A = s.Matrix(len(G),len(G),lambda i,j: int(G.has_edge(i,j)))
    ev = A.eigenvals()
    assert s.simplify(sum(m*z*z for z,m in ev.items() if z.is_negative)-neg)==0
    assert rho in ev and all((rho-z).is_nonnegative for z in ev)
    assert (neg-rho-Q(1,2)).is_positive
    assert (rho-j).is_positive and (j+1-rho).is_positive
    # For integer clique radius l, the margin is minimized at floor(rho)
    # or ceil(rho), by its piecewise-linear slopes -1 and +1.
    gaps = [s.simplify(neg-j-1), s.simplify(neg+j-2*rho)]
    assert all(d.is_nonnegative for d in gaps)
    print("exception rho, s^-, surplus over rho, two nearest clique gaps:",
          rho, neg, s.simplify(neg-rho), gaps)
```
