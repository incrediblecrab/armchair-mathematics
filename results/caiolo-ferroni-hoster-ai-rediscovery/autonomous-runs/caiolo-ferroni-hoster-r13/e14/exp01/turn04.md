```python
from math import comb, factorial
from fractions import Fraction
from itertools import product
from functools import lru_cache
import sympy as sp

# A same-ground-size conflict can occur INSIDE one laminar matroid:
# N = U_{1,2}^4 + U_{1,n-8}. Finish the four pairs at the four
# indicated steps, taking every singleton step in the large class.
def profile(r, doubles, m):
    d = [1 + (j in doubles) for j in range(1,r)] + [m]
    h=(r-1)//2
    # T[j] counts admissible orders of prefix keys with last maximum
    # among first j keys. D additionally forbids a final descent of maxima.
    D=T=[[0]*(h+1),[1]+[0]*h] if d[0]==1 else (
        [[0]*(h+1) for _ in range(d[0])] + [[factorial(d[0])]+[0]*h])
    for a in d[1:-1]:
        L=len(T)-1
        U=[[0]*(h+1) for _ in range(a)]
        V=[[0]*(h+1) for _ in range(a)]
        for j in range(L+1):
            w=factorial(a)*comb(j+a-1,a-1)
            u=[u0+w*y for u0,y in zip(U[-1],T[j])]
            v=[v0+w*(T[j][i]+(D[-1][i-1]-D[j][i-1] if i else 0))
               for i,v0 in enumerate(V[-1])]
            U.append(u); V.append(v)
        D,T=U,V
    return [sum(comb(m+j-1,j)*a[i] for j,a in enumerate(T)) for i in range(h+1)]

X=sp.Symbol("x")
def poly(c): return sp.Poly.from_list(c[::-1],X,domain=sp.QQ)
def sturm_counts(c,t):
    p=poly([x*(-1)**i for i,x in enumerate(c)])
    seq=p.sturm()
    def variations(y):
        a=[sp.sign(g.LC()) if y==sp.oo else sp.sign(g.eval(y)) for g in seq]
        a=[v for v in a if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    v0,vt,vi=map(variations,[0,t,sp.oo])
    assert p.eval(t)!=0
    return (v0-vt,v0-vi)

cases=[
    (18,6,[8,11,14,17],[1,6,11,16],235,512),
    (21,6,[8,14,17,20],[1,6,14,19],213,512),
    (24,6,[2,9,14,21],[12,14,16,18],45,16),
    (24,24,[2,9,16,21],[5,7,9,20],3,1)]
for r,q,A,B,num,den in cases:
    m=q-4
    print("same-matroid profile Sturm",r,"n",r-1+q,"m",m,"t",Fraction(num,den),
          [sturm_counts(profile(r,P,m),sp.Rational(num,den)) for P in [A,B]],flush=True)

# Independent direct kernel recurrence on orbit types for the whole matroid.
# Simplifying the four parallel pairs gives B_4 + U_{s-1,s} before
# truncation. An orbit is (size in B_4, size in U); saturated U has size s.
def kernel(r,s):
    top=(4,s)
    def rk(v): return min(r,v[0]+min(v[1],s-1))
    flats=sorted([v for v in product(range(5),list(range(s-1))+[s])
                  if rk(v)<r or v==top],key=rk)
    assert flats[-1]==top
    def le(v,w): return all(a<=b for a,b in zip(v,w))
    @lru_cache(None)
    def mu(v,w):
        if v==w: return 1
        return -sum(comb(w[0]-v[0],y[0]-v[0])*comb(w[1]-v[1],y[1]-v[1])*mu(v,y)
                    for y in flats if le(v,y) and le(y,w) and y!=w)
    H={top:[1]}
    for v in reversed(flats[:-1]):
        p=[0]*(r-rk(v))
        for w in flats:
            if w==v or not le(v,w): continue
            h=rk(w)-rk(v)
            k=[0]*(h+1)
            for y in flats:
                if le(v,y) and le(y,w):
                    k[rk(y)-rk(v)]+=(-1)**h*comb(w[0]-v[0],y[0]-v[0])*comb(w[1]-v[1],y[1]-v[1])*mu(v,y)
            assert sum(k)==0
            mult=comb(4-v[0],w[0]-v[0])*comb(s-v[1],w[1]-v[1])
            coef=0
            for i in range(h):
                coef-=k[i]
                for j,u in enumerate(H[w]): p[i+j]+=mult*coef*u
        H[v]=p
    return H[(0,0)]

for r,q in [(18,6),(21,6),(24,6),(24,24)]:
    s=r-1+q-8
    c=kernel(r,s)
    P=poly(c); F=P.sqf_part()
    assert c==c[::-1]
    # The polynomial at -t bounds roots without factoring.
    print("whole matroid",r,"class sizes",(2,2,2,2,s),
          "H* through middle",c[:(r+1)//2],
          "sf degree",F.degree(),"negative roots",F.count_roots(-sp.oo,0),flush=True)
```
