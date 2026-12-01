```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def design(kind,r,q,R):
    if kind=='U':
        return list(range(R))+[q],[[comb(q if a==R else a,b) if b<a else 1 for b in range(a+1)] for a in range(R+1)]
    ns=[0]+[(q**(j-1) if kind=='A' else (q**j-1)//(q-1)) for j in range(1,r+1)]
    L=[[1]+[(q**(j-i)*ga(j-1,i-1,q) if kind=='A' else ga(j,i,q)) for i in range(1,j+1)] for j in range(r+1)]
    return ns[:R]+ns[-1:], L[:R]+[L[-1][:R]+[1]]
def F(rank,row):
    if not rank:return [1]
    d=[0]*(rank+2)
    for p,c in row:
        gap=rank-len(p)+1; w=(-1)**(gap+1)*c
        for k,v in enumerate(p):
            d[k]+=w*v;d[k+gap+1]-=w*v
    a=0
    for k in range(rank+1):a+=d[k];d[k]=a
    return d[:-1]
def freeprod(M,N,cap):
    _,L=M; r=len(L)-1
    ns,K=N; s=len(K)-1
    # Number of k-subsets of an old j-flat spanning it.
    sp=[]
    for j in range(s+1):
        sp.append([comb(ns[j],k)-sum(K[j][i]*sp[i][k] for i in range(j)) if k<=ns[j] else 0 for k in range(cap)])
    @lru_cache(None)
    def direct(i,k):
        return F(i+k,[(direct(a,b),L[i][a]*comb(k,b)) for a in range(i+1) for b in range(k+1) if (a,b)!=(i,k)])
    top=[]
    for j in range(s+1):
        R=r+j if j<s else cap
        if R>=cap and j<s:break
        row=[]
        for a in range(min(r,R)):
            for k in range(min(R-a,ns[j]+1)):
                c=sum(K[j][i]*sp[i][k] for i in range(max(0,k-r+a+1),min(k,j)+1))
                if c:row.append((direct(a,k),L[r][a]*c))
        row.extend((top[b],K[j][b]) for b in range(j))
        top.append(F(R,row))
    if len(top)<=s:
        row=[]
        for a in range(min(r,cap)):
            for k in range(min(cap-a,ns[s]+1)):
                c=sum(K[s][i]*sp[i][k] for i in range(max(0,k-r+a+1),min(k,s)+1))
                if c:row.append((direct(a,k),L[r][a]*c))
        row.extend((v,K[s][b]) for b,v in enumerate(top))
        top.append(F(cap,row))
    h=top[-1][:]
    for p,c in row:
        gap=cap-len(p)+1
        for k,v in enumerate(p):h[k+gap]+=(-1)**gap*c*v
    assert h.pop()==0 and h==h[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(h[k])
        for a in range(cap-2*k):h[k+a]-=g[-1]*comb(cap-1-2*k,a)
    direct.cache_clear()
    return g
def score(g):
    if len(g)<3:return 1.
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(631);best=1;ct=0
for it in range(5500):
    data=[];Ds=[]
    for j in range(2):
        kind=rr.choice('UAPP');r=rr.randint(1,9);R=rr.randint(max(1,r-3),r)
        q=rr.choice([2,4,8,64,256,65536]) if kind!='U' else rr.choice([r,r+1,2*r,100*r,10**5*r])
        data.append((kind,r,q,R));Ds.append(design(kind,r,q,R))
    sr=sum(d[-1] for d in data);cap=rr.randint(min(5,sr),sr)
    g=freeprod(*Ds,cap);v=score(g);ct+=1
    if v<best:best=v;ex=data,cap,g
    if v<0:break
print("searched",ct,"closest",best,ex[:2])
if best<0:print(ex[-1])
```
