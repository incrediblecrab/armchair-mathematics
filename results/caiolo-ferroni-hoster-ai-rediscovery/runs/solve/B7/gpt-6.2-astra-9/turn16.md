```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np,time
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def design(kind,r,p):
    return tuple(tuple([1]+[(p**(i-j)*ga(i-1,j-1,p) if kind=='A' else ga(i,j,p)) for j in range(1,i+1)]) if kind!='U' else tuple([comb(p if i==r else i,j) for j in range(i)]+[1]) for i in range(r+1))
def calc(K,B,d,q,cap):
    # Core ambient dimension d, rational configuration K; full fibers over B.
    @lru_cache(None)
    def sub(i,d,e):
        c=[K[i][j]*ga(d-j,e-j,q) for j in range(i+1)]
        for j in range(i,0,-1):
            for k in range(j):c[k]-=c[j]*K[j][k]
        return c
    def row(i,b,d,r):
        for j in range(min(i+1,r)):
            yield j,0,j,K[i][j]
        for a in range(1,min(b+1,r)):
            for e in range(min(d+1,r-a)):
                w=B[b][a]*q**((d-e)*a)
                for j,v in enumerate(sub(i,d,e)):
                    if v:yield j,a,e,w*v
    @lru_cache(None)
    def f(i,b,d):
        r=b+d if b else i
        if not r:return (1,)
        h=[0]*(r+2)
        for j,a,e,v in row(i,b,d,r):
            gap=r-a-e;w=(-1)**(gap+1)*v
            for k,t in enumerate(f(j,a,e)):h[k]+=w*t;h[k+gap+1]-=w*t
        t=0
        for k in range(r+1):t+=h[k];h[k]=t
        return tuple(h[:-1])
    i=len(K)-1;b=len(B)-1;h=[0]*(cap+1)
    for j,a,e,v in row(i,b,d,cap):
        gap=cap-a-e;w=(-1)**(gap+1)*v
        for k,t in enumerate(f(j,a,e)):h[k]+=w*t;h[k+gap]-=w*t
    t=0
    for k in range(cap):t+=h[k];h[k]=t
    h.pop();assert h==h[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(h[k])
        for a in range(cap-2*k):h[k+a]-=g[-1]*comb(cap-1-2*k,a)
    f.cache_clear();sub.cache_clear()
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(67);best=1;ct=0
for it in range(4500):
    d=rr.randint(1,9);b=rr.randint(1,9);i=rr.randint(0,d);q=rr.choice([4,16,256,65536,2**32])
    if d+b<5:continue
    data=[];Ds=[]
    for r in [i,b]:
        k=rr.choice('UAPP')
        p=rr.choice([s for s in [2,4,16,256,q] if s<=q]) if k!='U' else rr.choice([r,r+1,max(r,q//2),max(r,q)])
        Ds.append(design(k,r,p));data.append((k,r,p))
    cap=rr.randint(5,d+b);g=calc(*Ds,d,q,cap);v=score(g);ct+=1
    if v<best:best=v;ex=d,q,data,cap,g
    if v<0:break
print("searched",ct,"closest",best,ex[:-1])
if best<0:print(ex[-1])
```
