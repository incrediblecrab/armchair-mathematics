```python
from math import comb,log,exp,prod
from functools import lru_cache as memo
from itertools import product
import numpy as np,random,time
@memo(None)
def Q(n,j,q):
    if not 0<=j<=n:return 0
    if not j or j==n:return 1
    return Q(n-1,j-1,q)+q**j*Q(n-1,j,q)
def norm(paths):
    p=[min(t,t[::-1]) for t in paths if t]
    return tuple(sorted(p))
def rank(P):
    return sum(1+sum(a-1 for a,q in t) for t in P)
@memo(None)
def pathlayers(path):
    n=len(path);out={}
    for mask in range(1<<(n-1)):
        bits=[0]+[(mask>>i)&1 for i in range(n-1)]+[0]; opts=[]
        for i,(r,q) in enumerate(path):
            u=bits[i]+bits[i+1];v=int(i>0)+int(i<n-1)-u
            z=[]
            for j in range(u,r+1):
                m=sum((-1)**k*comb(v,k)*Q(r-u-k,j-u-k,q) for k in range(v+1))
                if m:z.append((j,q if j>=2 else 1,m))
            opts.append(z)
        for tup in product(*opts):
            paths=[];w=[]
            for i,(j,q,m) in enumerate(tup):
                if j:w.append((j,q))
                if not bits[i+1]:
                    if len(w)>1:w=[v for v in w if v[0]>1] or [(1,1)]
                    paths.append(tuple(w));w=[]
            z=norm(paths); out[z]=out.get(z,0)+prod(v[2] for v in tup)
    return tuple(out.items())
@memo(None)
def layers(P):
    if len(P)==1:return pathlayers(P[0])
    out={}
    for t in product(*(pathlayers(p) for p in P)):
        z=norm(sum((v[0] for v in t),()));out[z]=out.get(z,0)+prod(v[1] for v in t)
    return tuple(out.items())
@memo(None)
def F(P):
    if not P:return (1,)
    return calc(P,rank(P),1)
def calc(P,r,aug):
    a=[0]*(r+aug+1)
    for K,m in layers(P):
        d=r-rank(K)
        if d<=0:continue
        if d%2==0:m=-m
        for i,v in enumerate(F(K)):
            a[i]+=v*m;a[i+d+aug]-=v*m
    for i in range(1,len(a)):a[i]+=a[i-1]
    return tuple(a[:-1])
def check(P,r):
    h=calc(P,r,0);d=r-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    if len(g)==3:return g[1]**2<4*g[2]*g[0],g[1]**2/(4*g[2]*g[0])-1
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    ls=[log(v)+s*j for j,v in enumerate(g)]
    rr=np.sort_complex(np.roots([exp(z-max(ls)) for z in ls[::-1]]))
    return max(abs(rr.imag)/abs(rr))>1.e-7,min(abs(rr[1:]/rr[:-1]-1))
def go():
    st=time.monotonic();random.seed(12331);count=0;best=(1e9,None)
    while time.monotonic()-st<200:
        p=tuple((random.randint(2,5),random.choice([1,2,16,4096,2**24])) for _ in range(random.randint(2,4)))
        P=norm([p]);R=rank(P)
        for r in {R,random.randint(5,R) if R>=5 else R}:
            if r<5:continue
            bad,z=check(P,r);count+=1
            if bad:print("candidate",p,r,calc(P,r,0));return
            if z<best[0]:best=z,(p,r)
        if count%30<2:F.cache_clear();layers.cache_clear();pathlayers.cache_clear()
    print(count,best)
go()
```
