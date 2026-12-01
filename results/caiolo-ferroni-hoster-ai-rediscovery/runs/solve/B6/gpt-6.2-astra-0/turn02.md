```python
from pathlib import Path
src = r'''
from math import comb, factorial
from functools import lru_cache
import itertools, numpy as np
from collections import Counter
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
# one factor (kind,rank,parameter). P=projective lattice; U=uniform; A=affine
@lru_cache(None)
def factors(f):
    kind,r,p=f
    if kind=='P':
        return [(('P',i,p),gauss(r,i,p)) for i in range(1,r+1)]
    if kind=='U':
        return [(('P',i,1),comb(p,i)) for i in range(1,r)]+[(f,1)]
    if kind=='A':
        return [(('A',i,p),gauss(r-1,i-1,p)*p**(r-i)) for i in range(1,r+1)]
def proper(fs,r):
    for entries in itertools.product(*[[(('',0,0),1)]+factors(f) for f in fs]):
        rank=sum(f[1] for f,c in entries)
        if rank>=r: continue
        sub=tuple(sorted(f for f,c in entries if f[1]))
        cnt=1
        for f,c in entries:cnt*=c
        yield rank,sub,cnt
def accum(fs,r):
    a=[[0]*(k+1) for k in range(r)]
    for k,sub,c in proper(fs,r):
        b=F(sub)
        for i,v in enumerate(b): a[k][i]+=c*v
    return a
def general(a,r,aug):
    out=[0]*(r+aug)
    for k,row in enumerate(a):
        s=(-1)**(r-k+1)
        for i,v in enumerate(row):
            for j in range(r-k+aug):
                out[i+j]+=s*v
    return tuple(out)
@lru_cache(None)
def F(fs):
    if not fs:return (1,)
    r=sum(f[1] for f in fs)
    return general(accum(fs,r),r,1)
def H(fs,r):
    return general(accum(fs,r),r,0)
def gamma(h):
    a=list(h); d=len(h)-1; out=[]
    assert a==a[::-1]
    for i in range(d//2+1):
        v=a[i];out.append(v)
        for j in range(d-2*i+1):
            a[i+j]-=v*comb(d-2*i,j)
    return tuple(out)
def quality(g):
    if len(g)<=2:return 1.
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/(g[1]**2) if g[1] else 0
    z=np.roots([float(v/max(g)) for v in reversed(g)])
    return -max(abs(z.imag)/(abs(z.real)+1e-100)) if any(z.imag) else min(abs(np.diff(np.sort(z.real)))/(np.abs(np.sort(z.real)[:-1])+1e-100))
'''
Path('dualc.py').write_text(src)
from dualc import *
for fs in [(('U',3,4),),(('P',5,4),),(('P',3,2),('P',3,19))]:
    r=min(5,sum(f[1] for f in fs)); h=H(fs,r); print(fs,h,gamma(h),quality(gamma(h)))
```

