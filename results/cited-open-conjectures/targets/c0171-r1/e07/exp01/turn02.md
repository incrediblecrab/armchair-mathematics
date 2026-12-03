```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, lcm
import networkx as nx
import sympy as S

# Certify signs of sums of integer multiples of 1/sqrt(n).
@lru_cache(None)
def split(n):
    a = next(a for a in range(isqrt(n), 0, -1) if n % (a*a) == 0)
    return a, n // (a*a)

def sign(terms):
    cs = Counter()
    for n, t in terms.items():
        a, p = split(n)
        cs[p] += Fraction(t, a*p)
    cs = {p:c for p,c in cs.items() if c}
    if not cs:
        return 0
    den = lcm(*(c.denominator for c in cs.values()))
    cs = {p:int(c*den) for p,c in cs.items()}
    bits = 32
    while True:
        lo = hi = 0
        for p,c in cs.items():
            f = isqrt(p << (2*bits))
            g = f + int(f*f != p << (2*bits))
            lo += min(c*f, c*g)
            hi += max(c*f, c*g)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        bits *= 2

def double(A, shared, omit):
    n = len(A)
    H = nx.Graph()
    for off in (0,n):
        lab = {v:v if v in shared else v+off for v in A if v not in omit}
        H.add_nodes_from(lab.values())
        H.add_edges_from((lab[u],lab[v]) for u,v in A.edges if u in lab and v in lab)
    return H

def add_edges(terms, G, edges, coeff):
    for u,v in edges:
        terms[G.degree(u)*G.degree(v)] += coeff

counts = Counter()
for A in nx.graph_atlas_g():
    if len(A)<3 or not nx.is_connected(A):
        continue
    for x in A:
        L = dict(nx.single_source_shortest_path_length(A,x))
        y = max(L,key=L.get)
        h, k = L[y], A.degree(x)
        if min(h,k)<2:
            continue
        counts["rooted cases"] += 1
        H = double(A,set(A[x]),{x})
        assert nx.shortest_path_length(H,y,y+len(A)) == 2*(h-1)
        counts["disconnected first folds"] += int(not nx.is_connected(H))
        counts["first folds with isolates"] += int(any(d==0 for _,d in H.degree()))
        m2 = max(A.degree(v) for v in A if L[v]<=2)
        T = Counter()
        add_edges(T,A,((u,v) for u,v in A.edges if x not in (u,v)),4)
        add_edges(T,H,H.edges,-2)
        for u in A[x]:
            T[m2*A.degree(u)] -= A.degree(u)-2
        sg = sign(T)
        assert sg >= 0, (list(A.edges),x,"local folding estimate",T)
        counts["exact equalities in local folding estimate"] += int(sg==0)
        for i in range(h+1):
            B = {v for v in A if L[v]<=i}
            J = double(A,B,set())
            assert nx.shortest_path_length(J,y,y if i==h else y+len(A)) == 2*(h-i)
            T = Counter()
            add_edges(T,A,A.edges,2)
            add_edges(T,A,A.subgraph(B).edges,-1)
            add_edges(T,J,J.edges,-1)
            sg = sign(T)
            assert sg>=0 and (i<h or sg==0), (list(A.edges),x,i,T)
            counts["closed balls"] += 1
            counts["saturated closed balls"] += int(i==h)
print("All connected atlas caps of order <=7 with k,h>=2 (each vertex as root):")
print(dict(counts))

# Saturation stress case above the large-degree threshold: root 19
# adjacent to 0 and 1 of K_19, height 2. Compare with two outside leaves.
A = nx.complete_graph(19)
A.add_edges_from([(19,0),(19,1)])
G = A.copy()
G.add_edges_from([(19,20),(19,21)])
def R(G):
    return S.simplify(sum(1/S.sqrt(G.degree(u)*G.degree(v)) for u,v in G.edges))
print("saturated stress case: I_h, violation ceiling, full R, full rad:",
      R(A), 2+1/S.sqrt(2), R(G), nx.radius(G))
charge = S.Rational(19)/(1+5*(S.Rational(9,20)+S.Rational(11,190)))
print("local charge strictly exceeds", charge, "> 3 > violation ceiling")

# Check base-to-tail growth even when j is already beyond the height.
# The same truncated ball supplies every incidence, not a nonexistent next layer.
z = S.symbols("z",nonnegative=True)
j = 10+z
d = (j+3)**2
gap = d/(j+S.Rational(11,4))-1-(j+5)*(S.Rational(9,20)+S.Rational(11,10)/d)
print("tail polynomial coefficients:",
      S.Poly(S.fraction(S.factor(gap))[0],z).all_coeffs())
```
