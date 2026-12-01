```python
from math import comb,prod
from functools import lru_cache as C
from itertools import product
import numpy as np, sympy as sp, random, time
@C(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    k=min(k,n-k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(i+1)-1 for i in range(k))
def nested(ds,rs,q):
    m=len(ds);r=sum(rs);types=[]
    for j in range(m+1):
        for suffix in product(*(range(min(d,r-sum(rs[:j]))+1) for d in ds[j:])):
            if sum(suffix)>r-sum(rs[:j]):continue
            u=ds[:j]+suffix
            null=0;k=0;free=0
            for i,(v,s) in enumerate(zip(u,rs)):
                free+=v-s
                if free>=null:null=free;k=i+1
            if k!=j:continue
            types.append((sum(u)-null,u))
    types.sort()
    R=[];H=[];F=[]
    for i,(k,u) in enumerate(types):
        h=[1]*max(1,1<<(k-1))
        if k>0:
            h[1:]=[0]*(len(h)-1)
            for j,(l,v) in enumerate(types[:i]):
                if not l or l==k:continue
                e=0;z=1;delta=0
                for a,b in zip(u,v):
                    if b>a:z=0;break
                    e+=delta*b;delta+=a-b;z*=ga(a,b,q)
                if z:
                    p=(1<<(l-1)); z*=q**e
                    for t,w in enumerate(F[j]):h[p+t]+=z*w
        F.append(h)
    h=F[-1];assert len(h)==1<<(r-1)
    for j in range(r-1):
        for s in range(len(h)):
            if s>>j&1:h[s]-=h[s^(1<<j)]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s<<1):g[s.bit_count()]+=h[-1-s]
    return g
def score(g):
    import math
    n=len(g)-1;sc=(math.log(g[0])-math.log(g[-1]))/n
    logs=[math.log(z)+sc*j for j,z in enumerate(g)]
    rr=np.sort(np.roots(np.exp(np.array(logs[::-1])-max(logs))))
    return min(np.diff(rr)/abs(rr[1:])) if max(abs(rr.imag))<1e-6 else -1
random.seed(545);best=(1000,None);start=time.time()
for it in range(22000):
    r=random.randrange(5,11);m=random.randrange(1,min(4,r)+1)
    cuts=sorted(random.sample(range(1,r),m-1))+[r]
    rs=tuple(b-a for a,b in zip([0]+cuts,cuts));ds=tuple(s+random.choice([0,1,2,4,9,21]) for s in rs)
    q=random.choice([1,2,4,7,23,128]);g=nested(ds,rs,q);score0=score(g)
    if score0<best[0]:best=(score0,(ds,rs,q,g))
    if score0<0 or time.time()-start>165:break
print(it,round(time.time()-start,1),best)
```
