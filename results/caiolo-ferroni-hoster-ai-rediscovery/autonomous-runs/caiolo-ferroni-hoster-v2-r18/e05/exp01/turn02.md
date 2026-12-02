```python
from functools import cache
from math import comb, floor
from fractions import Fraction
import numpy as np

def add(k, terms):
    a = [0]*(1+k//2)
    for c,p in terms:
        for i,v in enumerate(p):
            a[i] += c*v
    return tuple(a)

@cache
def segment(k):
    return tuple((-1)**i*comb(k-i,i) for i in range(1+k//2))

@cache
def prod(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return tuple(v)

@cache
def boolean(k):
    return (1,) if not k else add(k, ((comb(k,i)*(-1)**(k-i+1),
        prod(boolean(i),segment(k-i))) for i in range(k)))

@cache
def whole(s,h,j):
    k = s+j
    return add(k, [(comb(h,i)*comb(j,b)*(-1)**(k-i-b+1),
        prod(boolean(i+b),segment(k-i-b))) for i in range(s) for b in range(j+1)]
        + [(comb(j,b)*(-1)**(j-b+1),prod(whole(s,h,b),segment(j-b)))
           for b in range(j)])

@cache
def ordinary(r,k):
    return tuple((-1)**(r-k+1)*v for v in prod(boolean(k),segment(r-k-1)))

@cache
def U(r,n):
    return add(r-1, ((comb(n,k),ordinary(r,k)) for k in range(r)))

@cache
def slice_(r,s,h,j):
    return add(r-1, [((-1)**(r-s-j+1),prod(whole(s,h,j),segment(r-s-j-1)))]
               + [(-comb(h,i),ordinary(r,i+j)) for i in range(s,min(h,r-j-1)+1)])

def endpoint(r,s,h,m):
    n = h+m
    N = comb(n,r-1)
    # Distinct caps claim disjoint (r-1)-subsets: simultaneous claims would
    # force at least s_i+s_j-|H_i intersect H_j| >= r elements.
    W = sum(comb(h,i)*comb(m,r-1-i) for i in range(s,min(h,r-1)+1))
    delta = add(r-1, ((comb(m,j),slice_(r,s,h,j)) for j in range(r-s)))
    return tuple(W*a+N*b for a,b in zip(U(r,n),delta))

def evalsign(p,t):
    a,b=t.numerator,t.denominator
    d=len(p)-1
    v=sum(c*a**i*b**(d-i) for i,c in enumerate(p))
    return (v>0)-(v<0)

def smallfrac(lo,hi):
    if lo>=hi:
        return None
    for b in range(1,10001):
        a=floor(b*lo)+1
        if a<b*hi:
            return Fraction(a,b)
    return Fraction((lo+hi)/2).limit_denominator(10**9)

for r in range(6,13):
    d=(r-1)//2
    lows=[(-float('inf'),None)]*(d-1)
    highs=[(float('inf'),None)]*(d-1)
    probs=[]
    polys=[]
    for s in range(1,r):
        for dh in (0,1,2,4,8,16,40,100,1000,10**5):
            for dm in (0,1,2,4,8,16,40,100,1000,10**5):
                h,m=s+1+dh,r-s+dm
                par=(s,h,m)
                for p in (endpoint(r,s,h,m),U(r,h+m)):
                    polys.append(p)
                    if min(p)<=0:
                        probs.append((par,'nonpositive coefficients',p))
                        continue
                    roots=np.roots([c/p[-1] for c in reversed(p)])
                    if max(abs(x.imag) for x in roots)>1e-8:
                        probs.append((par,'numerically complex',p))
                        continue
                    roots=sorted(x.real for x in roots)
                    for i in range(d-1):
                        if roots[i]>lows[i][0]: lows[i]=(roots[i],par)
                        if roots[i+1]<highs[i][0]: highs[i]=(roots[i+1],par)
    cuts=[smallfrac(lo[0],hi[0]) for lo,hi in zip(lows,highs)]
    cert=(not probs and all(t is not None for t in cuts) and
          all(evalsign(p,t)==(-1)**(d-i-1)
              for p in polys for i,t in enumerate(cuts)))
    print("r",r,"virtual packing endpoints",len(polys)//2,"problems",len(probs),
          "first problem",probs[:1],"rational cuts",list(map(str,cuts)),
          "all signs exact",cert,flush=True)
    print("bounds",[(round(lo,6),lp,round(hi,6),hp)
                    for (lo,lp),(hi,hp) in zip(lows,highs)],flush=True)
assert U(3,4)==(3,5) and U(6,6)==(1,52,136)
```
