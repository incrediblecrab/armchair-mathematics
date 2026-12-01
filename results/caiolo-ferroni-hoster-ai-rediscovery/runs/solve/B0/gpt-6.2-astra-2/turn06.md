```python
from functools import lru_cache as memo
from itertools import product
from collections import Counter
from math import comb,prod
import numpy as np
import sympy as sp

@memo(None)
def parts(n,m):
    if n==0:return ((),)
    return tuple((i,)+p for i in range(1,min(n,m)+1) for p in parts(n-i,i))

# Partition a labelled set into b connected blocks.  A block contained in
# a single nonsingleton part is forbidden, even if the block is a singleton:
# those singletons have already been selected separately.
@memo(None)
def blocks(p,s):
    if not p and not s:return (1,)
    p0=p[0] if p else 0
    ans=[0]*(sum(p)+s+1)
    for vs in product(*(range(v+1) for v in p)):
        if p and not vs[0]:continue
        for w in range((not p),s+1):
            if w==0 and sum(v!=0 for v in vs)<2:continue
            u=prod(comb(v-(i==0),h-(i==0)) for i,(v,h) in enumerate(zip(p,vs)))
            u*=comb(s-(not p),w-(not p))
            pp=tuple(sorted((v-h for v,h in zip(p,vs) if v>h),reverse=True))
            for b,c in enumerate(blocks(pp,s-w)):ans[b+1]+=u*c
    return tuple(ans)

@memo(None)
def upper(shape):
    p=tuple(v for v in shape if v>1);s=shape.count(1);cnt=Counter()
    for kept in product(*(range(v+1) for v in p)):
        w=prod(comb(v,k) for v,k in zip(p,kept))
        rem=tuple(sorted((v-k for v,k in zip(p,kept) if v>k),reverse=True))
        for b,c in enumerate(blocks(rem,s)):
            if c:
                t=tuple(sorted(tuple(k for k in kept if k)+(1,)*b,reverse=True))
                cnt[t]+=c*w
    return cnt

@memo(None)
def chow(sh):
    r=sum(sh)-1
    if not r:return (1,)
    h=[0]*r+[(-1)**r]
    for t,c in upper(sh).items():
        j=sum(sh)-sum(t)
        if j==0:continue
        mult=-(-1)**j*c
        for k,a in enumerate(chow(t)):
            for l in range(k,k+j+1):h[l]+=mult*a
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(h[:-1])

def gamma(h):
    a=list(h); d=len(a)-1;g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return g
x=sp.Symbol("x")
def score(g):
    z=sorted(np.roots([c/g[0]*(g[0]/g[-1])**(i/(len(g)-1)) for i,c in reversed(list(enumerate(g)))]),key=lambda a:a.real)
    if any(abs(a.imag)>abs(a.real)*1e-5 for a in z):return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:])).real

best=(1.,None);tot=0
for n in range(6,19):
    for sh in parts(n,n-1):
        g=gamma(chow(sh));v=score(g);tot+=1
        if v<best[0]:best=v,sh
        if v<0:
            f=sp.Poly.from_list(g[::-1],x)
            print("suspect",sh,g,f.count_roots(-sp.oo,0),flush=True)
            raise SystemExit
    print(n,tot,best,flush=True)
```

