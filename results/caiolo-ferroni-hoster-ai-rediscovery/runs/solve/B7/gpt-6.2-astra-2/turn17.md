```python
# Move from ordinary split matroids to q-analogues, where a single
# exceptional subspace can replace many different geometric hyperplanes.
# Ground elements are the points of F_q^n. Give a vector subspace W rank
# min(r, dim W, k + dim W - dim(W intersect H_i) for all i).
# If dim(H_i intersect H_j)<=2k-r, the rank defects do not overlap below
# full rank. Consequently the gamma-vector depends linearly on their count.
import math, time, random
import numpy as np
from functools import lru_cache as memo
from fractions import Fraction
@memo(None)
def Q(n,j,q):
    if j<0 or j>n:return 0
    if j==0 or j==n:return 1
    return Q(n-1,j-1,q)+q**j*Q(n-1,j,q)
@memo(None)
def coeff(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
def inc(h,p,c,t):
    if t:
        for i,x in enumerate(p):
            for j,y in enumerate(c):h[i+j]+=t*x*y
@memo(None)
def uni(r,n,q,aug):
    if r<2:return (1,)
    h=[0]*((r if aug else r-1)//2+1)
    for d in range(r):
        inc(h,uni(d,d,q,True),coeff(r-d-(not aug)),(-1)**(r-d+1)*Q(n,d,q))
    return tuple(h)
@memo(None)
def lost(n,k,h,d,q):
    return sum(Q(h,i,q)*Q(n-h,d-i,q)*q**((h-i)*(d-i)) for i in range(max(k,d-n+h),min(h,d)+1))
@memo(None)
def delta(r,n,q,k,h,aug):
    a=[0]*((r if aug else r-1)//2+1)
    for d in range(k,r):
        g=coeff(r-d-(not aug));sgn=(-1)**(r-d+1)
        inc(a,uni(d,d,q,True),g,-sgn*lost(n,k,h,d,q))
        if d-k<=n-h:
            p=uni(d,h+d-k,q,True);de=delta(d,h+d-k,q,k,h,True)
            inc(a,[x+y for x,y in zip(p,de)],g,sgn*Q(n-h,d-k,q))
    return tuple(a)
def sign(p,t):
    a,b=t.as_integer_ratio();v=p[-1];scale=1
    for z in reversed(p[:-1]):
        scale*=b;v=v*a+z*scale
    return (v>0)-(v<0)
def gaps(h):
    if min(h)<=0:return None
    s=Fraction(h[0]*(len(h)-1),h[1])
    lg=[math.log(c)+i*(math.log(s.numerator)-math.log(s.denominator)) for i,c in enumerate(h)]
    z=sorted(np.roots([math.exp(y-max(lg)) for y in reversed(lg)]),key=lambda a:a.real)
    return [s*Fraction(float((a.real+b.real)/2)) for a,b in zip(z,z[1:])]
def test(h,ts):
    return ts is not None and min(h[0],h[-1])>0 and all(t<0 for t in ts) and all(a<b for a,b in zip(ts,ts[1:])) and all(sign(h,t)==(-1)**(len(h)-2-i) for i,t in enumerate(ts))
def run(r,n,q,k,h):
    a=uni(r,n,q,False);b=delta(r,n,q,k,h,False)
    j=2*k-r
    # Grassmannian packing upper bounds, including the orthogonal bound.
    c=1 if j<max(0,2*h-n) else min(Q(n,j+1,q)//Q(h,j+1,q),
                                      Q(n,n-2*h+j+1,q)//Q(n-h,n-2*h+j+1,q))
    v=[x+c*y for x,y in zip(a,b)]
    for p in (v,a):
        ts=gaps(p)
        if test(a,ts) and test(v,ts):return 1
    for m in {1,c,c//2,c//4,3*c//4}:
        p=[x+m*y for x,y in zip(a,b)]
        if not test(p,gaps(p)):
            import sympy as sp
            P=sp.Poly.from_list(p[::-1],sp.Symbol('t'))
            count=sum(mul for _,mul in P.intervals())
            if count<P.degree():
                print("BAD PENCIL; need subspace packing of size",m,": r,n,q,k,h =",r,n,q,k,h,"gamma",p,flush=True)
                return -1
    return 0
start=time.monotonic();cert=n=0;random.seed(8194)
for _ in range(6000):
    r=random.randrange(5,24);n=random.randrange(r+1,2*r+15)
    q=random.choice([2,3,7,31,257])
    k=random.randrange(1,r);h=random.randrange(k+1,n-r+k+1)
    z=run(r,n,q,k,h);n=1  # counts are kept independently below
    if z<0:break
    cert+=z
    if time.monotonic()-start>235:break
print("parameter draws",_+1,"entire feasible count range exactly certified",cert)
```
