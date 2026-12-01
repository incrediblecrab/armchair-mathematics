```python
# Search Higgs lifts of projective and affine geometries, including truncations.
# The kth elongation has rank function min(|X|, rk_original(X)+k).
# Its flats are the subsets of nullity < k and the original flats of nullity >= k.
from functools import lru_cache as C0
from math import comb, log, exp
from collections import Counter
import sympy as sp, numpy as np, time
C=C0(None)
@C
def gb(d,j,q):
    if j<0 or j>d:return 0
    if j==0 or j==d:return 1
    return gb(d-1,j-1,q)+q**j*gb(d-1,j,q)
def flats(d,j,q,A):
    if A and j:return q**(d-j)*gb(d-1,j-1,q)
    return gb(d,j,q)
def size(d,q,A):
    if d==0:return 0
    return q**(d-1) if A else (q**d-1)//(q-1)
@C
def spanning(j,m,q,A):
    if m<j or m>size(j,q,A):return 0
    return comb(size(j,q,A),m)-sum(flats(j,i,q,A)*spanning(i,m,q,A) for i in range(j))
def evaluate(r,rows):
    f=[0]*(r+1);h=[0]*(r+1)
    for i,n,v in rows:
        d=r-i;s=n*(-1)**d
        for j,b in enumerate(v):
            u=b*s;h[j+d]+=u
            for z in range(j,j+d+1):f[z]-=u
    h=[a+b for a,b in zip(h,f)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f),tuple(h[:-1])
@C
def B(r):
    if r==0:return (1,),(1,)
    return evaluate(r,[(j,comb(r,j),B(j)[0]) for j in range(r)])
@C
def lift(d,q,A,k,r):
    n=size(d,q,A)
    assert r<=min(n,d+k)
    if r==0:return B(0)
    if r==n:return B(r)
    rows=[];bo=Counter()
    for j in range(min(r,d)+1):
        nb=flats(d,j,q,A);s=size(j,q,A)
        for m in range(j,min(r,s+1,j+k)):
            bo[m]+=nb*spanning(j,m,q,A)
        if j+k<r and s>=j+k:
            rows.append((j+k,nb,lift(j,q,A,k,j+k)[0]))
    rows.extend((m,v,B(m)[0]) for m,v in bo.items() if v)
    return evaluate(r,rows)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(1+d//2):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def inspect(g):
    assert min(g)>0
    logs=[log(v) for v in g]; m=len(g)-1
    w=[a-logs[0]+i*(logs[0]-logs[-1])/m for i,a in enumerate(logs)]
    roots=np.roots([exp(a-max(w)) for a in reversed(w)])
    if any(abs(z.imag)>1e-7*abs(z) for z in roots):
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
        if any(f.count_roots(-sp.oo,0)<f.degree() for f,e in p.sqf_list()[1]):return -1
    z=sorted(abs(i) for i in roots)
    return min(b/a for a,b in zip(z,z[1:]))
best={}; cnt=0; start=time.time()
for q in [2,3,5,11,31,128,1024]:
    for A in [False,True]:
        for d in range(3,17):
            for k in range(0,8):
                for r in range(max(5,d+k-4),min(d+k,size(d,q,A))+1):
                    h=lift(d,q,A,k,r)[1];g=gamma(h);v=inspect(g);cnt+=1
                    if v<best.get(r,(1e99,))[0]:best[r]=v,(d,q,A,k,r)
                    if v<0:
                        print("FOUND: ambient rank, field order, affine?, elongation, final rank:",(d,q,A,k,r))
                        print("H",h,"gamma",g,flush=True);raise SystemExit
    if time.time()-start>175:break
print("searched",cnt,"smallest consecutive absolute-root ratios:",sorted(best.items()))
```
