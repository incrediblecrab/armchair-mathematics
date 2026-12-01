```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R,Q = ring("q",sp.ZZ)
q = Q.as_expr()
def gamma(k):
    r=k+3
    @cache
    def gb(n,j):
        if j==0 or j==n: return R.one
        return gb(n-1,j-1)+Q**j*gb(n-1,j)
    def mon(d):
        return [R((-1)**d*int(i==d)) for i in range(r+1)]
    def sub(h,v,d,m):
        for i in range(r+1):
            h[i]-=(-1)**d*m*sum(v[max(i-d,0):i+1])
    H={}
    for d in (2,1,0):
        for j in reversed(range(k+1)):
            for a in range(2 if d==0 else 1):
                h=mon(k+2-d-j)
                for e,l in product(range(d,3),range(j,k+1)):
                    z=e+l-d-j
                    if z:
                        m=gb(k-j,l-j)*Q**((k-l)*(e-d))
                        sub(h,H[e,l,a if e==0 else 0],z,m*(a if (d,e)==(0,1) else 1))
                H[d,j,a]=h
    cols=[mon(r)]+[[R.zero]*(r+1) for _ in range(3)]
    for d,j in product(range(3),range(k+1)):
        m=gb(k,j)*Q**((k-j)*(d+1))
        v=H[d,j,0]
        sub(cols[(1,2,0)[d]],v,d+j+1,m)
        if d==0:
            sub(cols[3],[b-c for b,c in zip(H[d,j,1],v)],j+1,m)
    out=[]
    for h in cols:
        assert h[r]==0 and h[:r]==h[:r][::-1]
        g=[]
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
        out.append(g)
    return out

# For rank 5, attempt the stronger discriminant bound B^2>8AC.
cols=gamma(2)
E=[Q*b-2*a-Q**2*c for a,b,c in cols]
e0,en,eL,eI=E
F=2*eI+eL
def stats(p,q0):
    a=sp.Poly(p.as_expr(),q).shift(q0)
    return (a.degree(),min(a.all_coeffs()))
# If eL<0 and F<0, use 2L<=I<=n*min(q+1,n-1).
# The lower bound for 2E is concave in n on [3,q+2] and affine above q+2.
for q0 in (2,3,4):
    print("rank 5 shift",q0,"(degree,min coeff), in order -eL,-F, bound at 3,"
          " bound at q+2, tail slope:",
          [stats(f,q0) for f in (-eL,-F,2*e0+6*en+6*F,
                                  2*e0+2*(Q+2)*en+(Q+2)*(Q+1)*F,2*en+(Q+1)*F)])
for q0 in (2,3):
    for hist in ([(3,3,6),(4,6,12)] if q0==2 else [(3,3,6)]):
        print("rank 5 exact E",q0,hist,sum(int(e.evaluate(Q,q0))*a for e,a in zip(E,(1,*hist))))
# Exact sharpness test on the grid {0,...,(q-3)/2} x F_q as q grows through odd primes.
m=(q-1)/2
hist=(1,m*q,q**2+m,m*q*(q+1))
g=[sp.Poly(sum(c.as_expr()*a for c,a in zip(row,hist)),q) for row in zip(*cols)]
print("half-grid leading terms (degree, LC)",[(f.degree(),f.LC()) for f in g])
print("half-grid limiting B^2/(4AC)",sp.limit(g[1].as_expr()**2/(4*g[0].as_expr()*g[2].as_expr()),q,sp.oo))

# For rank 7 seek a single rational function of q as the inner separator.
cols=gamma(4)
verts=[(u,6,v,w) for u in (0,2) for v,w in ((6,12),(6,6*(Q+1)),(3*(Q+1),6*(Q+1)))]
gs=[[sum(c*a for c,a in zip(row,vert)) for row in zip(*cols)] for vert in verts]
def evalclr(g,z,b):
    return sum(c*z**i*b**(3-i) for i,c in enumerate(g))
for a,b,c in [(4,11,3),(4,11,2),(4,11,4),(3,8,2),(3,8,1),(3,8,3),(2,5,2),(2,5,1)]:
    z=-(a*Q-c)
    results=[stats(-evalclr(g,z,b),2) for g in gs]
    print("rank 7 inner (a,b,c) for -(a*q-c)/b",(a,b,c),"global min",min(mn for d,mn in results))
    if min(mn for d,mn in results)>0:
        print("  per vertex, ordered u then (v,w)",results)
        break
print("rank 7 outer -q:",[stats(evalclr(g,-Q,1),2) for g in gs])
print("rank 7 cubic coefficient:",[stats(g[-1],2) for g in gs])
print("rank 7 constant at actual S is (1-n-L+I) times",sp.factor(cols[0][0].as_expr()))
print("tested field-histogram pairs per rank:",sum([2,10,52,22,39,55,51,64,76,82,94,129,126,156,212,216]))
```
