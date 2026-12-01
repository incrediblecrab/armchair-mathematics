```python
from math import comb
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def base(r,n,q=1,aff=False):
    a=list(range(r+1)); B=[]
    for i in a:
        N=n if i==r else i
        B.append({j: (1 if j==i or j==0 else (q**(N-j)*gb(N-1,j-1,q) if aff else gb(N,j,q))) for j in range(i+1)})
    return a,B
def prod(P,Q,r):
    a,B=P;b,C=Q
    L=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<r]+[(len(a)-1,len(b)-1)]
    idx={v:i for i,v in enumerate(L)}
    return [a[i]+b[j] for i,j in L[:-1]]+[r],[{idx[k,l]:u*v for k,u in B[i].items() for l,v in C[j].items() if (k,l) in idx} for i,j in L]
def calc(P):
    a,B=P; h=[]
    for i,b in enumerate(B):
        if i==0: h.append([1]);continue
        r=a[i]; D=[0]*(r+2)
        for j,c in b.items():
            if j==i:continue
            d=r-a[j];c*=(-1)**(d+1)
            for k,t in enumerate(h[j]):
                v=c*t
                D[k]+=v;D[k+d+1]-=v
        for k in range(1,r+1): D[k]+=D[k-1]
        h.append(D[:r+1])
    v=h[-1][:]
    for j,c in B[-1].items():
        if j==len(a)-1:continue
        for k,t in enumerate(h[j]):v[k]+=(-1)**(a[-1]-a[j])*c*t
    assert v[0]==0 and v[1:]==v[:0:-1]
    d=len(v)-2;g=[]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
def metric(g):
    if len(g)<3:return 1
    arr=np.array([v/g[0] for v in g]);s=arr[-1]**(-1/(len(g)-1))
    R=np.roots((arr*s**np.arange(len(g)))[::-1])
    if max(abs(x.imag) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
for r in [5,7,9,13,16]:
    for q,n,af in [(1,r,0),(1,2*r,0),(1,100,0),(2,r,0),(7,r,0),(3,r,1)]:
        g=calc(base(r,n,q,af))
        print(r,q,n,af,round(metric(g),4),g if r==5 else '')
random.seed(100)
pool=[]
for z in range(500):
    n=random.randrange(1,13);r=random.randint(1,n);q=random.choice([1,1,1,2,3,7,53]);af=q>1 and random.random()<.3
    if q==1 and random.random()<.3:n=random.choice([60,400,900])
    if q==1:
        P=list(range(r+1)),[{j:(comb(n if i==r else i,j) if j<i else 1) for j in range(i+1)} for i in range(r+1)]
    else:P=base(r,n,q,af)
    pool.append((P,(r,n,q,af)))
best=(2,None)
for _ in range(4000):
    (P,A),(Q,B)=random.choices(pool,k=2)
    s=P[0][-1]+Q[0][-1]
    if s<5:continue
    r=random.randint(5,min(s,17))
    if len(P[0])*len(Q[0])>350:continue
    T=prod(P,Q,r);g=calc(T);m=metric(g)
    if m<best[0]:best=m,(A,B,r,g)
    if m<0:break
    if len(T[0])<50 and random.random()<.12: pool.append((T,(A,B,r)))
print("best",best,flush=True)
```
