```python
# A split matroid has rank-r independent sets cut out by |I cap H_i|<=k_i.
# If |H_i cap H_j|<=k_i+k_j-r, no proper independent flat hits two
# constraints. Its change from the uniform flag vector is consequently
# additive. Test multiple identical splits, including duals of paving
# matroids with all special hyperplanes drawn from finite geometries.
import math, time
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
from math import comb
@memo(None)
def fib(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def inc(a,b,c,m):
    if not m:return
    for j,y in enumerate(c):
        v=m*y
        for i,x in enumerate(b):a[i+j]+=v*x
@memo(None)
def unif(r,n,aug):
    if r<2:return (1,)
    h=[0]*((r if aug else r-1)//2+1)
    for k in range(r):
        inc(h,unif(k,k,True),fib(r-k if aug else r-k-1),(-1)**(r-k+1)*comb(n,k))
    return tuple(h)
@memo(None)
def prodF(k,h,s):
    if s==0:return unif(k,h,True)
    r=k+s
    a=[0]*(r//2+1)
    for d in range(r):
        v=sum(comb(h,i)*comb(s,d-i) for i in range(max(0,d-s),min(k,d+1)))
        inc(a,unif(d,d,True),fib(r-d),(-1)**(r-d+1)*v)
        if d>=k:
            inc(a,prodF(k,h,d-k),fib(r-d),(-1)**(r-d+1)*comb(s,d-k))
    return tuple(a)
@memo(None)
def delta(r,n,k,h):
    a=[0]*((r-1)//2+1)
    for d in range(k,r):
        v=sum(comb(h,i)*comb(n-h,d-i) for i in range(max(k,d-n+h),min(h,d)+1))
        inc(a,unif(d,d,True),fib(r-d-1),(-1)**(r-d+1)*v)
        if d-k<=n-h:
            inc(a,prodF(k,h,d-k),fib(r-d-1),(-1)**(r-d+1)*comb(n-h,d-k))
    return a
def cert(h):
    if len(h)<3:return True
    if len(h)==3:return h[1]*h[1]>=4*h[0]*h[2]
    s=Fraction(h[0]*(len(h)-1),h[1])
    ln=math.log(s.numerator)-math.log(s.denominator)
    lg=[math.log(c)+i*ln for i,c in enumerate(h)]
    roots=sorted(np.roots([math.exp(y-max(lg)) for y in reversed(lg)]),key=lambda z:z.real)
    ts=[s*Fraction(float((a.real+b.real)/2)) for a,b in zip(roots,roots[1:])]
    if not all(t<0 for t in ts) or not all(a<b for a,b in zip(ts,ts[1:])):return False
    for j,t in enumerate(ts):
        p,q=t.as_integer_ratio();v=h[-1];scale=1
        for a in reversed(h[:-1]):
            scale*=q;v=v*p+a*scale
        if v*(-1)**(len(h)-2-j)<=0:return False
    return True
def run(r,n,k,h,c,tag):
    a=unif(r,n,False);b=delta(r,n,k,h);p=[x+c*y for x,y in zip(a,b)]
    if not cert(p):
        import sympy as sp
        P=sp.Poly.from_list(p[::-1],sp.Symbol('t'))
        nr=sum(m for _,m in P.intervals())
        if nr<P.degree():
            print("FOUND",r,n,k,h,c,tag,p,"real root count",nr,flush=True)
            return False
    return True
def geom(N,h,c,J,tag):
    # N points in a design with c blocks of size h and intersections <=J.
    # Choose the original quota k, then check every compatible total rank
    # r for both the original matroid and its dual.
    for k in range(max(J+1,1),h):
        for r in range(k+1,min(2*k-J,N-h+k-1)+1):
            pairs=[(r,k,h),(N-r,N-h-r+k,N-h)]
            for rank,quota,size in pairs:
                if not 5<=rank<=48 or not 1<=quota<size:continue
                for m in set([1,max(1,c//2),c]):
                    yield rank,N,quota,size,m,tag
cases=set()
for q in (2,3,4,5,7):
    n=q*q+q+1
    cases.update(geom(n,q+1,n,1,("PG lines",q)))
    cases.update(geom(q*q,q,q*(q+1),1,("AG lines",q)))
for t in range(3,8):
    n=2**t
    cases.update(geom(n,n//2,2*(n-1),n//4,("affine binary hyperplanes",t)))
for t in range(2,7):
    n=2**(t+1)-1
    cases.update(geom(n,2**t-1,n,2**(t-1)-1,("binary projective hyperplanes",t)))
cases.update(geom(24,8,759,4,("Witt octads",)))
cases.update(geom(12,6,132,4,("Witt hexads",)))
start=time.monotonic();done=0
for args in sorted(cases,key=lambda t:(t[0],t[1],t[2],t[3],t[4])):
    if not run(*args):break
    done+=1
    if time.monotonic()-start>235:break
print("exactly certified split instances",done,"of",len(cases),flush=True)
```
