```python
import networkx as nx
import sympy as s
from collections import Counter
from fractions import Fraction as Q

x = s.symbols("x")
F = lambda z: z + (s.sqrt(1 + 4*z) - 1)/2
for z, threshold in [(s.Rational(4,3), 2), (s.Rational(2,3), s.Rational(13,12))]:
    margin = s.simplify(F(z) - threshold)
    assert margin.is_positive
    print("compression", z, "exact margin", margin)

def spectrum(G):
    A = s.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
    p = A.charpoly(x).as_poly()
    roots = [(Q(a), Q(b)) for (a,b), mult in p.intervals(eps=s.Rational(1,65536))
             for _ in range(mult)]
    return roots[::-1]

def square_lb(a,b):
    return min(a*a,b*b) if a*b > 0 else Q(0)

def blowup_lb(roots):
    ans = Q(-1,4)  # g(g-1)
    for a,b in roots[2:]:
        if a == b == -1:
            continue  # zero shifted mode stays zero
        if b <= -1:
            ans += b*(b+1)
        elif a >= 0:
            ans += a*(a+1)
        else:
            ans -= Q(1,4)
    return ans

tested, reduced, old = Counter(), Counter(), Counter()
near = {}
weak = []
minima = {}
for G in nx.graph_atlas_g():
    n = len(G)
    if n < 1:
        continue
    roots = spectrum(G)
    connected = nx.is_connected(G)
    complete = G.number_of_edges() == n*(n-1)//2
    if connected:
        b_lo = sum(min(hi,0)**2 for lo,hi in roots)
        b_hi = sum(min(lo,0)**2 for lo,hi in roots)
        margin = b_lo - roots[0][1]
        two = nx.is_bipartite(nx.complement(G))
        required = Q(0) if complete else Q(1,2) if two else Q(1)
        assert margin >= required, (n, nx.to_graph6_bytes(G,header=False), margin, required)
        cls = "clique" if complete else "two cliques" if two else "needs >=3 cliques"
        tested[cls] += 1
        if cls not in near or margin < near[cls][0]:
            near[cls] = (margin, b_hi-roots[0][0], nx.to_graph6_bytes(G,header=False).strip())
    if len({frozenset(G[v]) | {v} for v in G}) != n:
        continue
    E = sum(square_lb(a+1,b+1) for a,b in roots[2:])
    S = sum(max(a,0)**2 for a,b in roots[2:])
    s3 = max(roots[2][0],0)**2 if n >= 3 else 0
    if E+s3 < 5:
        old[n] += 1
    if E+S >= Q(3,2):
        continue
    reduced[n] += 1
    if connected and not complete:
        lb = blowup_lb(roots)
        if n not in minima or lb < minima[n]:
            minima[n] = lb
        if lb <= 0:
            weak.append((n,nx.to_graph6_bytes(G,header=False).strip(),lb))

print("exact local checks by class", dict(tested))
print("lowest certified b-r intervals and graph6 witnesses", near)
print("twin-free potential parents, cutoff 5, including disconnected", sorted(old.items()))
print("twin-free potential parents, cutoff 3/2, including disconnected", sorted(reduced.items()))
print("uniform Delta lower bounds for connected noncomplete surviving cores", minima)
print("uncertified cores", weak)
```
