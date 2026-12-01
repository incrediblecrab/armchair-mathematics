```python
from functools import lru_cache
from collections import Counter
from itertools import product
from math import comb,prod,log,exp
import time, random, numpy as np
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
# A vector matroid over GF(q). The pages D+V_i are subspaces, direct
# modulo a common D. Keep their projective points outside D and those
# in one fixed e-dimensional subspace of D.
def book(d,e,vs):
    vs=tuple(sorted(v for v in vs if v))
    if not vs:return (e,e,())
    if e==d and len(vs)==1:return (d+vs[0],)*2+((),)
    return (d,e,vs)
def rk(m):return m[0]+sum(m[2])
@C
def rows(m,q,r):
    d,e,vs=m
    out=Counter()
    for c in range(min(d,r-1)+1):
        for f in range(max(0,c+e-d),min(c,e)+1):
            n=gb(e,f,q)*gb(d-e,c-f,q)*q**((e-f)*(c-f))
            for vv in product(*(range(min(v,r-1-c)+1) for v in vs)):
                k=sum(vv)
                if c+k>=r or k==0 and f<c:continue
                out[book(c,f,vv)]+=n*prod(gb(v,j,q) for v,j in zip(vs,vv))*q**((d-c)*k)
    return tuple(out.items())
@C
def hf(m,q,r):
    if r==0:return (1,),(1,)
    f=[0]*(r+1);h=f.copy()
    for a,v in rows(m,q,r):
        k=rk(a);s=(-1)**(r-k-1)*v
        for i,g in enumerate(hf(a,q,k)[1]):
            h[i]-=s*g
            for j in range(r-k+1):f[i+j]+=s*g
    h=[a+b for a,b in zip(h,f)]
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),tuple(f)
def quality(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(g)))
    a=np.array([log(x) for x in g]);a-=np.linspace(a[0],a[-1],len(a))
    z=np.sort(np.roots(np.exp(a[::-1])))
    return min(abs(z[:-1]/z[1:]-1)),max(abs(z.imag)/abs(z))>1.e-6,g
start=time.time();best=(100,None);n=0;rng=random.Random(921)
while time.time()-start<90 and n<6500:
    d=rng.randint(1,8);e=rng.randint(0,d);v=[rng.randint(1,4) for _ in range(rng.randint(2,4))]
    q=rng.choice([2,4,31,257,16384])
    m=book(d,e,v)
    if rk(m)<5:continue
    r=rng.randint(5,min(rk(m),15))
    h=hf(m,q,r)[0];s,b,g=quality(h);n+=1
    if s<best[0]:best=s,(m,q,r)
    if b:print("candidate",m,q,r,h,g);break
    if n%350==0:rows.cache_clear();hf.cache_clear()
print(n,best)
```
