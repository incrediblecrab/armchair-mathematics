```python
import networkx as nx
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt

# Canonical exact representation: product j^(-1/2) = sqrt(s)/(a*s), j=a^2*s.
@lru_cache(None)
def radical(j):
    a = max(i for i in range(1, isqrt(j)+1) if j % (i*i) == 0)
    s = j // (a*a)
    return s, Fraction(1, a*s)

def index(g):
    z = Counter()
    for u,v in g.edges():
        s,c = radical(g.degree(u)*g.degree(v))
        z[s] += c
    return z

def diff(x,y):
    return {s:x.get(s,0)-y.get(s,0) for s in x.keys() | y.keys()
            if x.get(s,0) != y.get(s,0)}

def sign(z):
    if not z:
        return 0
    for bits in (32,64,128,256):
        L = U = 0
        for s,c in z.items():
            a = isqrt(s << (2*bits))
            b = a + (a*a != s << (2*bits))
            L += c*(a if c > 0 else b)
            U += c*(b if c > 0 else a)
        if L > 0: return 1
        if U < 0: return -1
    raise ArithmeticError(z)

atlas = [g for g in nx.graph_atlas_g() if 3 <= len(g) <= 5
         and nx.is_connected(g) and g.number_of_edges() >= len(g)]
roots = [(g,b,nx.eccentricity(g,b)) for g in atlas for b in g]
stats = Counter()
example = None
for A,a,K in roots:
    for B,b,H in roots:
        if H > K: continue
        nA = len(A)
        G = nx.disjoint_union(A,B)
        G.add_edge(a,nA+b)
        T = A.copy()
        nx.add_path(T,[a]+list(range(nA,nA+H+1)))
        r = nx.radius(G)
        assert r == nx.radius(T)
        assert all(nx.eccentricity(G,x)==nx.eccentricity(T,x) for x in A)
        assert T.number_of_edges()-len(T) < G.number_of_edges()-len(G)
        z = diff(index(G),index(T))
        sg = sign(z)
        assert sg >= 0
        stats[("tied" if H==K else "unequal", "equal R" if not sg else "strict R")] += 1
        if example is None:
            example = (sorted(A.edges()),a,sorted(B.edges()),b,H,r,index(G),index(T),z)
print("rooted cyclic sides:",len(roots),"; bridge-replacement results:",dict(stats))
print("first exact comparison (a radical dictionary maps s to the coefficient of sqrt(s)):",example)

# Check the algebra behind summing all core-edge deletions symbolically.
import sympy as sp
d,b,q,C,P = sp.symbols("d b q C P")
k = d-b
ell = sp.Rational(1,2)-(d-1)*q
print("summed endpoint identity residual:",
      sp.expand(q*((k-1)*C+k*P)-C/2 - (q*k*P-(ell+b*q)*C)))
x,y = sp.symbols("x y", positive=True)  # x=sqrt(d), y=sqrt(d-1)
print("deficit identity modulo x^2-y^2=1:",
      sp.rem(sp.expand(2*(sp.Rational(1,2)-y*y*(x/y-1))-(x-y)**2),
             x*x-y*y-1,x))
```
