```python
from pathlib import Path
src = r'''
from math import comb
from itertools import product
from functools import lru_cache as cache
import numpy as np
from fractions import Fraction
@cache(None)
def ga(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def P(n,q): return ('p',n,q)
def T(a,r): return a if r==rk(a) else ('t',r,a)
def S(*aa):
    aa=tuple(sorted(a for a in aa if rk(a)))
    return ('s',sum(rk(a) for a in aa),aa) if len(aa)>1 else aa[0] if aa else P(0,1)
def rk(a): return a[1]
@cache(None)
def lower(a):
    s,r,b=a
    if s=='p': return {P(i,b):ga(r,i,b) for i in range(r+1)}
    if s=='t': return {**{k:c for k,c in lower(b).items() if rk(k)<r},a:1}
    if s=='s':
        d={}
        for terms in product(*(lower(k).items() for k in b)):
            k=S(*(j for j,c in terms)); w=1
            for _,c in terms: w*=c
            d[k]=d.get(k,0)+w
        return d
@cache(None)
def aug(a):
    r=rk(a)
    if r==0:return (1,)
    p=[0]*(r//2+1)
    for k,c in lower(a).items():
        d=r-rk(k)
        if not d:continue
        for i,v in enumerate(aug(k)):
            for j in range(d//2+1):
                p[i+j]+=(-1)**(d+j+1)*comb(d-j,j)*v*c
    return tuple(p)
@cache(None)
def gamma(a):
    # F_gamma(aug_top(a)) / t = H_gamma(a)
    r=rk(a); p=[0]*((r+1)//2+1)
    for k,c in lower(a).items():
        d=r+1-rk(k)
        for i,v in enumerate(aug(k)):
            for j in range(d//2+1):
                p[i+j]+=(-1)**(d+j+1)*comb(d-j,j)*v*c
    assert p[0]==0
    return tuple(p[1:])
def defect(g):return g[1]**2-4*g[0]*g[2]
def status(a):
    g=gamma(a)
    if len(g)==3:return float(Fraction(defect(g),g[1]**2))
    arr=np.array([float(Fraction(v,g[0])) for v in g])
    roots=np.roots(arr[::-1])
    if max(abs(roots.imag))>0.000001: return -1
    return min((abs((z-y)/(z+y)) for z,y in zip(sorted(roots),sorted(roots)[1:])),default=1)
'''
Path("dcmsearch.py").write_text(src)
exec(src)
print(gamma(T(P(4,1),3)),gamma(P(5,2)))
best=(1,'')
for r in (5,6,7,8,9,10,11):
 for n in (r,r+2):
  for q in (2,8,256):
   for j in (2,3,4,5):
    for h in (1,2,16,256):
     a=T(S(P(n,q),P(j,h)),r)
     v=status(a)
     if v<best[0]: best=v,(r,n,q,j,h),gamma(a)
print(best)
```
