```python
from math import comb, log, exp, prod
from functools import lru_cache
from collections import Counter
from itertools import product
import random, numpy as np, time

# Three full projective subspaces. The only relations between the arms
# are (v,v,-v) for v in a common d-dimensional coefficient space.
def engine(q):
    @lru_cache(None)
    def G(n,k):
        if k<0 or k>n:return 0
        if k==0 or k==n:return 1
        return G(n-1,k-1)+q**k*G(n-1,k)
    def mu(k):return (-1)**k*q**comb(k,2)
    @lru_cache(None)
    def dis(n,ks):
        a,b,c=ks
        if b+c>n:return 0
        return G(n,a)*G(n-a,b)*q**(a*b)*sum(
            mu(x)*mu(y)*G(a,x)*G(b,y)*G(n-x-y,c-x-y)
            for x in range(a+1) for y in range(b+1))
    @lru_cache(None)
    def row(A,d,r):
        out=Counter()
        for e in range(d+1):
            for ks in product(range(d-e+1),repeat=3):
                if sum(ks)+2*e>=r:continue
                m=G(d,e)*dis(d-e,tuple(sorted(ks)))
                if not m:continue
                for ext in product(*(range(a-d+1) for a in A)):
                    B=tuple(e+k+t for k,t in zip(ks,ext))
                    if sum(B)-e>=r:continue
                    out[tuple(sorted(B)),e]+=m*prod(G(a-d,t)*q**((d-e-k)*t) for a,t,k in zip(A,ext,ks))
        return out
    @lru_cache(None)
    def F(A,d):
        r=sum(A)-d
        if not r:return (1,)
        f=[0]*(r+2)
        for (B,e),m in row(A,d,r).items():
            gap=r-sum(B)+e;w=(-1)**(gap+1)*m
            for k,v in enumerate(F(B,e)):f[k]+=w*v;f[k+gap+1]-=w*v
        a=0
        for k in range(r+1):a+=f[k];f[k]=a
        return tuple(f[:-1])
    def gam(A,d,r):
        h=[0]*(r+1)
        for (B,e),m in row(A,d,r).items():
            gap=r-sum(B)+e;w=(-1)**(gap+1)*m
            for k,v in enumerate(F(B,e)):h[k]+=w*v;h[k+gap]-=w*v
        a=0
        for k in range(r):a+=h[k];h[k]=a
        h.pop(); assert h==h[::-1]
        g=[]
        for k in range((r+1)//2):
            g.append(h[k])
            for j in range(r-2*k):h[k+j]-=g[-1]*comb(r-1-2*k,j)
        return g
    return gam
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(67);best=1;ct=0;start=time.time()
for q in [2,16,256,65536]:
    gam=engine(q)
    for it in range(260):
        d=rr.randint(1,5);A=tuple(sorted(d+rr.randint(0,4) for _ in range(3)))
        if sum(A)-d<5:continue
        r=rr.randint(5,min(17,sum(A)-d));g=gam(A,d,r);v=score(g);ct+=1
        if v<best:best=v;ex=A,d,r,q,g
        if v<0 or time.time()-start>225:break
    if best<0 or time.time()-start>225:break
print("searched",ct,"closest",best,ex[:4])
if best<0:print(ex[-1])
```
