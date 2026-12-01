```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np
rng=random.Random(741)
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def pg(r,q):return [(j,{i:ga(j,i,q) for i in range(j+1)}) for j in range(r+1)]
def un(r,n):return [(j,{i:comb(j if j<r else n,i) if i<j else 1 for i in range(j+1)}) for j in range(r+1)]
def mul(A,B,r,cone=0):
    C=[];ix={}
    for i,(k,d) in enumerate(A):
        for j,(l,e) in enumerate(B):
            if k+l>=r and (i,j)!=(len(A)-1,len(B)-1):continue
            ix[i,j]=len(C)
            C.append((min(r,k+l),{ix[a,b]:v*w*(cone**((l-B[b][0])*A[a][0]) if cone else 1)
                       for a,v in d.items() for b,w in e.items() if (a,b) in ix}))
    return C
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def gamma(A):
    G=[]
    for i,(k,d) in enumerate(A):
        if i==0:G.append([1]);continue
        last=i==len(A)-1;g=[0]*((k-last)//2+1)
        for j,v in d.items():
            if j==i:continue
            t=k-A[j][0];v*=1 if t%2 else -1
            for b,w in enumerate(u(t-last)):
                p=v*w
                for a,c in enumerate(G[j]):g[a+b]+=p*c
        G.append(g)
    return G[-1]
def margin(g):
    h=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
best=(1,None)
for _ in range(6000):
    r=rng.choice([5,6,7,9,11]);q=2**rng.choice([1,2,4,8,16])
    k=rng.randrange(2,r+1);A=pg(k,q);desc=[('pg',k,q)]
    for h in range(rng.randrange(1,5)):
        l=rng.randrange(1,r); t=min(k+l,rng.randrange(3,r+1) if h<2 else r); op=rng.randrange(3)
        if op==0:
            b=2**rng.randrange(1,10);B=pg(l,b);desc.append(('prodPg',l,b,t))
        elif op==1:
            b=rng.choice([l,l+2,100,10000000]);B=un(l,b);desc.append(('prodUn',l,b,t))
        else:B=pg(l,q);desc.append(('cone',l,q,t))
        A=mul(A,B,t,q if op==2 else 0);k=t
        if len(A)>130:break
    if k<5:continue
    g=gamma(A);b=margin(g)
    if b<best[0]:best=b,desc
    if b<0:print('candidate',b,desc,g);break
print(best)
```
