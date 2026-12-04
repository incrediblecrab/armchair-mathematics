```python
from itertools import combinations_with_replacement
from math import comb
import sympy as sp

# Independent k=1 check using literal intersections, not neighborhood bounds.
def small_tables(m):
    order = sorted(range(1 << m), key=lambda x: (
        x.bit_count(), tuple(i for i in range(m) if x >> i & 1)))
    N = len(order)
    mu = [[m + 1] * (N + 1) for _ in range(N + 1)]
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            mu[x][y] = min(mu[x-1][y], mu[x][y-1],
                           (order[-x] & order[-y]).bit_count())
    out = set()
    for e,s,l,f in combinations_with_replacement(range(N + 1), 4):
        for z in ((e,s,l,f), (e,l,s,f)):
            if all(mu[z[i]][z[j]] + (i & j).bit_count() >= 2
                   for i in range(4) for j in range(4)):
                out.add(z)
    return sorted(out)

A,B = map(small_tables, (3,4))
def dot(u,v):
    return sum(u[i]*v[3-i] for i in range(4))
M = max(dot(u,v) for u in A for v in B)
winners = [(u,v) for u in A for v in B if dot(u,v)==M]
print("k=1 labelled feasible counts",len(A),len(B),
      "pairs",len(A)*len(B),"maximum",M,"ties",len(winners))
print("k=1 winning tables up to simultaneous bit swap",
      [(u,v) for u,v in winners if (u,v)<=
       ((u[0],u[2],u[1],u[3]),(v[0],v[2],v[1],v[3]))])

# One short all-k polynomial certificate. Normalize sizes by C=binom(4k,k).
# The two interpolating triangles have these four vertices (l,f).
vs = [(0,0),(0,1),(0,2),(1,1)]
z,R = sp.symbols("z R")
k = z+2
P = R/2-sp.Rational(3,8)
W = 3*k/(4*(4*k-1))
V = sp.Rational(3,4)-W
a = [P-W,P,P+W,P+W+V,P+W+2*V]
b = [R-1,R-sp.Rational(3,4),R,R+sp.Rational(3,4),R+3*k/(k+1)]
def vertex(arr,l,f):
    return [arr[2+h] for h in (-f,-l,l,f)]
gaps = {}
for i,(l,f) in enumerate(vs):
    U = vertex(a,l,f)
    for j,(m,g) in enumerate(vs):
        Y = vertex(b,m,g)
        score = sum(U[t]*Y[s] for t,s in enumerate((3,1,2,0)))
        poly = sp.Poly(sp.cancel(64*(k+1)*(4*k-1)*(2*R**2-score)), R,z)
        assert poly.is_zero or poly.degree(R)<=1
        gaps[i,j] = poly.as_expr()
zero = [ij for ij,h in gaps.items() if h==0]
print("zero corners (ordered vertex indices)",zero)
for r in (1,sp.Rational(3,2)):
    entries = [sp.Poly(h.subs(R,r),z) for h in gaps.values() if h!=0]
    assert all(v.degree()<=2 and all(c.is_Integer and c>=0 for c in v.all_coeffs())
               and v.nth(0)>0 for v in entries)
    print("R",r,"nonzero polynomials",len(entries),
          "componentwise minima [constant, linear, quadratic]",
          [min(v.nth(i) for v in entries) for i in range(3)])
print("k=1 M and all-k tie check:",M==50,set(zero)=={(2,0),(3,3),(3,0)})
```
