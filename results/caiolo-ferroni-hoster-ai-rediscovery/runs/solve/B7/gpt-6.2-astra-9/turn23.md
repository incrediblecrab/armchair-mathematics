```python
from math import comb, log, exp
from itertools import product
from functools import lru_cache
import random, numpy as np, time
rr=random.Random(236)
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Generic subspace arrangements with overlap dimensions prescribed by
# a sum of (restricted) uniform polymatroids, populated by finite geometries.
def compute(D,p,Q,r):
    m=len(D)
    masks=[[i for i in range(m) if not b>>i&1] for b in range(1<<m)]
    @lru_cache(None)
    def rk(J):return min(r,min(t+sum(J[i] for i in arr) for t,arr in zip(p,masks)))
    flats=[];polys=[]
    for J in sorted(product(*(range(d+1) for d in D)),key=sum):
        s=rk(J)
        if J!=D and (s==r or any(rk(J[:i]+(j+1,)+J[i+1:])==s for i,j in enumerate(J) if j<D[i])):continue
        row=[]
        for (K,t),f in zip(flats,polys):
            if any(k>j for k,j in zip(K,J)):continue
            w=(-1)**(s-t+1)
            for i,(k,j) in enumerate(zip(K,J)):
                if Q[i]<0:w*=comb(-Q[i] if j==D[i] else j,k) if k<j else 1
                else:w*=ga(j,k,Q[i])
            row.append((s-t,w,f))
        h=[0]*(s+2)
        for gap,w,f in row:
            for a,v in enumerate(f):h[a]+=w*v;h[a+gap+int(J!=D)]-=w*v
        a=0
        for k in range(s+1):a+=h[k];h[k]=a
        flats.append((J,s));polys.append(h[:-1] if s else [1])
    h=h[:r];assert h==h[::-1]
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
best=1;ct=0;start=time.time()
for it in range(30000):
    m=rr.choice([3,3,4,4,5]);subs=rr.choices(range(1,1<<m),k=rr.randint(2,7))
    weights=[(rr.randint(1,min(3,b.bit_count())),rr.randint(1,3)) for b in subs]
    p=[sum(w*min((b&i).bit_count(),k) for b,(k,w) in zip(subs,weights)) for i in range(1<<m)]
    D=tuple(min(rr.randint(1,6),p[1<<i]) for i in range(m))
    if not all(D):continue
    mx=min(p[b]+sum(D[i] for i in range(m) if not b>>i&1) for b in range(1<<m))
    if mx<5:continue
    r=rr.randint(5,min(14,mx));Q=tuple(rr.choice([2,4,256,2**24,-d,-2**16]) for d in D)
    g=compute(D,p,Q,r);v=score(g);ct+=1
    if v<best:best=v;ex=D,p,Q,r,g
    if v<0 or time.time()-start>175:break
print("searched",ct,"closest",best,ex[:-1])
if best<0:print(ex[-1])
```
