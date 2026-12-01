```python
# Add arbitrarily many generic points in the span of a chosen flat X of a
# projective geometry. Work over a transcendental extension of F_q. A flat
# either contains X (and all new points), or consists of an old subspace A
# and b new points with b < dim X - dim(A intersect X). Count subflats
# by intersection dimension. Also allow deleting the original points of X
# (the remaining points span every old subspace not contained in X).
from functools import cache
from math import comb
from time import monotonic
from random import Random
import sympy as sp
x=sp.Symbol("x")
@cache
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def H(r,s,n,q):
    # In this run keep all original points. Upper flat has old dimensions
    # (a,i); b counts generic points, or all n in the saturated case.
    @cache
    def f(a,i,b):
        d=a+(b if i<s else 0)
        if not d:return (1,)
        p=[0]*(d+1)
        for t in range(i+1):
            for e in range(a-i+1):
                c=t+e; number=ga(i,t,q)*ga(a-i,e,q)*q**((i-t)*e)
                for k in (range(min(b,s-t-1)+1) if t<s else [n]):
                    j=c+(k if t<s else 0)
                    if j>=d:continue
                    mult=number*(comb(b,k) if t<s else 1)*(-1)**(d-j+1)
                    for h,u in enumerate(f(c,t,k)):
                        for l in range(d-j+1):p[l+h]+=mult*u
        return tuple(p)
    # By Prop 4.7: H=F*(zeta^rev)^sgn. Equivalently xH=F*zeta^sgn.
    # Their difference yields (x-1)H on subtracting. More directly, in the
    # last-flat recursion defining F the q-integer minus 1 is x[d]_x.
    p=[0]*r
    for t in range(s+1):
        for e in range(r-s+1):
            a=t+e;number=ga(s,t,q)*ga(r-s,e,q)*q**((s-t)*e)
            for k in (range(min(n,s-t-1)+1) if t<s else [n]):
                j=a+(k if t<s else 0)
                if j>=r:continue
                mult=number*(comb(n,k) if t<s else 1)*(-1)**(r-j+1)
                for h,u in enumerate(f(a,t,k)):
                    for l in range(r-j):p[l+h]+=mult*u
    assert p==p[::-1]
    return p
def gamma(h):
    d=len(h)-1;g=h[:d//2+1]
    for i in range(len(g)):
        for j in range(i+1,len(g)):g[j]-=g[i]*comb(d-2*i,j-i)
    return g
def real(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,e in p.sqf_list()[1])
print("PG(4,2) check",H(5,3,0,2),flush=True)
rng=Random(65629);start=monotonic();tests=0;bad=None;tight=1
while monotonic()-start<210:
    r=rng.choice([5,6,7,8,9,10,11,12]);s=rng.randrange(2,r+1)
    q=rng.choice([2,3,5,11,101,1009,65537])
    n=rng.choice([1,2,7,q**rng.randrange(1,r+1),10**6])
    h=H(r,s,n,q);g=gamma(h);tests+=1
    if len(g)==3:tight=min(tight,1-4*g[0]*g[2]/g[1]**2)
    if not real(g):bad=(r,s,n,q,h,g);break
print("Projective geometries with principal extensions",tests,"failure",bad,"tightest quadratic",tight)
```
