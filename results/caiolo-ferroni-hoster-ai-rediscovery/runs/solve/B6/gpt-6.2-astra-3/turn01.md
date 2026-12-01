```python
from pathlib import Path
src = '''
from math import comb, factorial
from functools import lru_cache
from itertools import product, combinations
import numpy as np
import sympy as sp
x=sp.Symbol("x")
def add(a,b,m=1):
    if len(a)<len(b): a.extend([0]*(len(b)-len(a)))
    for i,c in enumerate(b): a[i]+=m*c
    return a
def seg(a,n):
    out=[0]*(len(a)+n-1)
    for i,c in enumerate(a):
        for j in range(n): out[i+j]+=c
    return out
def gamma(h):
    r=len(h)-1; g=[]
    for i in range(r//2+1):
        g.append(h[i]-sum(c*comb(r-2*j,i-j) for j,c in enumerate(g)))
    return g
def bad(g):
    if len(g)<3: return False
    if len(g)==3: return g[1]**2<4*g[0]*g[2]
    gg=np.array([v/max(g) for v in g])
    rr=np.roots(gg[::-1])
    return max(abs(rr.imag),default=0)>1e-6
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
# factor (kind,param,rank): PG(q), Boolean, partition lattice, Dowling lattice etc.
@lru_cache(None)
def down(f):
    kind,p,r=f
    if kind=='p': return tuple((((kind,p,j),),gauss(r,j,p)) for j in range(r+1))
    if kind=='u':
        return tuple((((('p',1,j),),comb(p,j)) if j<r else ((f,),1)) for j in range(r+1))
    raise ValueError(f)
def canon(s): return tuple(sorted(f for f in s if f[2]))
@lru_cache(None)
def layers(s):
    out={}
    for v in product(*(down(f) for f in s)):
        k=canon(sum((z[0] for z in v),()))
        m=1
        for z in v: m*=z[1]
        out[k]=out.get(k,0)+m
    return tuple(out.items())
def rank(s): return sum(f[2] for f in s)
@lru_cache(None)
def F(s):
    r=rank(s)
    if not r:return [1]
    a=[]
    for k,m in layers(s):
        d=r-rank(k)
        if d: add(a,seg(F(k),d+1),(-1)**(d+1)*m)
    return a
def H(s,r=None):
    if r is None:r=rank(s)
    a=[]
    for k,m in layers(s):
        d=r-rank(k)
        if d>0: add(a,seg(F(k),d),(-1)**(d+1)*m)
    return a
'''
Path('dual_search.py').write_text(src)
exec(src)
for r in [5,6,7]:
    for q in [2,13,256]:
        h=H((('p',q,r),))
        print(r,q,gamma(h),bad(gamma(h)))
found=False
for r in range(5,11):
    for q in [2,8,64,1024]:
        for a,b in [(r,k) for k in (1,2,4,8,r+4)]+[(r-2,2),(r-3,3),(r-1,1)]:
            for t,p in [('p',1),('p',q),('p',2),('u',max(b+1,60))]:
                s=canon((('p',q,a),(t,p,b)))
                g=gamma(H(s,r))
                if bad(g):
                    print('candidate',r,s,g); found=True; break
            if found:break
        if found:break
    if found:break
print('done')
```
