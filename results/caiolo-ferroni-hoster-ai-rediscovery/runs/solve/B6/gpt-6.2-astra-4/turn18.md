```python
from math import comb,log
from functools import lru_cache as C
import random,numpy as np,sympy as sp
@C(None)
def ga(n,k,q):
    if not 0<=k<=n:return 0
    k=min(k,n-k)
    if not k:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Nested q-matroid: adjoin m free q-dimensions, truncate to rank R+k.
# Flat (i,j) restricts to the ith prefix extended by j free q-dimensions.
def nested(steps,q):
    R=[0];D=[0];L=[{}]
    for k,m in steps:
        r=R[-1]+k;i=len(R)-1;R.append(r);D.append(D[-1]+m)
        nxt={}
        for (u,j),v in (L[-1]|{(i,0):1}).items():
            for n in range(min(m,r-1-R[u]-j)+1):
                key=u,j+n
                nxt[key]=nxt.get(key,0)+v*ga(m,n,q)*q**((D[i]-D[u]-j)*n)
        L.append(nxt)
    @C(None)
    def calc(i,j):
        r=R[i]+j
        if not r:return (1,), (1,)
        f=[0]*(r+2);h=f[:]
        for (u,v),m in (L[i]|{(i,0):1}).items():
            for n in range(j+1):
                d=r-R[u]-v-n
                if not d:continue
                a=(-1)**(d+1)*m*ga(j,n,q)*q**((D[i]-D[u]-v)*n)
                for k,b in enumerate(calc(u,v+n)[0]):
                    z=a*b;f[k]+=z;f[k+d+1]-=z;h[k+d]-=z
        for k in range(r):f[k+1]+=f[k]
        return tuple(f[:r+1]),tuple(f[k]+h[k] for k in range(r))
    h=calc(len(steps),0)[1]
    d=len(h)-1;a=list(h);g=[]
    for i in range(d//2+1):
        z=a[i];g.append(z)
        for j in range(d-2*i+1):a[i+j]-=z*comb(d-2*i,j)
    assert not any(a)
    return g,h
def gap(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    logs=np.array([log(v) for v in g])
    logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
    rs=np.roots(np.exp(logs[::-1]-max(logs)))
    if any(v.imag for v in rs):return -1
    z=sorted(abs(v) for v in rs);return min(1-a/b for a,b in zip(z,z[1:]))
best=(1,None);random.seed(30601)
for r in (5,6,7,8,9,10,12,15,20):
    for _ in range(400 if r<=12 else 50):
        ends=sorted(random.sample(range(1,r),random.randrange(1,min(6,r))))+[r]
        steps=[(b-a,b-a+random.choice([0,1,2,4,8,17])) for a,b in zip([0]+ends,ends)]
        q=random.choice([2,3,7,101]);g,h=nested(steps,q);v=gap(g)
        if v<best[0]:best=v,(steps,q)
        if v<0:
            p=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
            if p.count_roots(-sp.oo,0)<p.degree():print('HIT',steps,q,h,flush=True);raise SystemExit
    print(r,best,flush=True)
```
