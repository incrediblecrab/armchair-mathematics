```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np,time
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Generic compression of two disjoint blocks of q-coordinates over an
# extension field, then restriction to the images of all rational points.
def calc(A,B,a,b,r,q):
    def rank(u,v,s):return min(s,s-u+a,s-v+b,a+b)
    @lru_cache(None)
    def row(U,V,S):
        R=min(r,rank(U,V,S)); out=[]
        # A subspace intersects U+V with pure dimensions u,v and a graph
        # of an isomorphism between two z-dimensional quotient subspaces.
        for u in range(U+1):
            if a<=u<A:continue
            for v in range(V+1):
                if b<=v<B:continue
                for z in range(min(U-u,V-v)+1):
                    h=u+v+z
                    m=ga(U,u,q)*ga(V,v,q)*ga(U-u,z,q)*ga(V-v,z,q)
                    for j in range(z):m*=q**z-q**j
                    for e in range(S-U-V+1):
                        s=h+e; k=rank(u,v,s)
                        if k>=R:break
                        out.append(((u,v,s),R-k,m*ga(S-U-V,e,q)*q**((U+V-h)*e)))
        return out
    @lru_cache(None)
    def f(U,V,S):
        R=min(r,rank(U,V,S))
        if not R:return (1,)
        h=[0]*(R+2)
        for t,gap,c in row(U,V,S):
            w=(-1)**(gap+1)*c
            for j,v in enumerate(f(*t)):h[j]+=w*v;h[j+gap+1]-=w*v
        v=0
        for j in range(R+1):v+=h[j];h[j]=v
        return tuple(h[:-1])
    h=[0]*(r+1)
    for t,gap,c in row(A,B,A+B):
        w=(-1)**(gap+1)*c
        for j,v in enumerate(f(*t)):h[j]+=w*v;h[j+gap]-=w*v
    v=0
    for j in range(r):v+=h[j];h[j]=v
    h.pop();assert h==h[::-1]
    g=[]
    for k in range((r+1)//2):
        g.append(h[k])
        for j in range(r-2*k):h[k+j]-=g[-1]*comb(r-1-2*k,j)
    f.cache_clear();row.cache_clear()
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(631);best=1;ct=0;start=time.time()
for it in range(5000):
    A=rr.randint(2,10);B=rr.randint(2,10);a=rr.randint(1,A);b=rr.randint(1,B)
    if a+b<5:continue
    q=rr.choice([2,4,16,256,65536]);r=rr.randint(5,a+b);g=calc(A,B,a,b,r,q);v=score(g);ct+=1
    if v<best:best=v;ex=A,B,a,b,r,q,g
    if v<0 or time.time()-start>210:break
print("searched",ct,"closest",best,ex[:-1])
if best<0:print(ex[-1])
```
