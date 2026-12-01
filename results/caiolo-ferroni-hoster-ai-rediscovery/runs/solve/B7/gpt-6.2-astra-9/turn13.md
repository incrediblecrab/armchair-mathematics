```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product
import random, numpy as np
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Generic images of projective geometry with rank bounds on a fixed flag.
def search(D,C,q):
    @lru_cache(None)
    def info(D):
        defect=0;last=0;s=0
        for i,(d,c) in enumerate(zip(D,C)):
            s+=d
            if s-c>=defect:defect=s-c;last=i+1
        return s-defect,last
    def flats(D):
        for B in product(*(range(d+1) for d in D)):
            if B==D:continue
            s,last=info(B)
            if B[:last]!=D[:last]:continue
            w=1;a=0
            for b,d in zip(B,D):w*=ga(d,b,q)*q**(a*b);a+=d-b
            yield B,s,w
    @lru_cache(None)
    def F(D):
        r=info(D)[0]
        if not r:return (1,)
        f=[0]*(r+2)
        for B,s,w in flats(D):
            gap=r-s;w*=(-1)**(gap+1)
            for k,v in enumerate(F(B)):f[k]+=w*v;f[k+gap+1]-=w*v
        a=0
        for k in range(r+1):a+=f[k];f[k]=a
        return tuple(f[:-1])
    h=list(F(D));r=info(D)[0]
    for B,s,w in flats(D):
        gap=r-s;w*=(-1)**gap
        for k,v in enumerate(F(B)):h[k+gap]+=w*v
    F.cache_clear();info.cache_clear()
    assert h.pop()==0 and h==h[::-1]
    g=[]
    for k in range((r+1)//2):
        g.append(h[k])
        for a in range(r-2*k):h[k+a]-=g[-1]*comb(r-1-2*k,a)
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(67);best=1;ct=0
for it in range(1250):
    D=tuple(rr.randint(2,7) for _ in range(rr.choice([2,2,3,3,4])))
    C=tuple(__import__('itertools').accumulate(rr.randint(1,d) for d in D))
    if not 5<=C[-1]<=15:continue
    q=rr.choice([2,8,64,256,65536]);g=search(D,C,q);v=score(g);ct+=1
    if v<best:best=v;ex=D,C,q,g
    if v<0:break
print("searched",ct,"closest",best,ex[:3])
if best<0:print(ex[-1])
```
