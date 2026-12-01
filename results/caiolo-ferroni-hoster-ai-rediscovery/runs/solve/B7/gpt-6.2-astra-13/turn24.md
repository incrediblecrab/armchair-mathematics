```python
from math import comb,factorial
from itertools import combinations
from functools import cache
from collections import Counter
import numpy as np,time
@cache
def Z(k):return tuple((-1)**i*comb(k-i,i) for i in range(1+k//2))
def flag(s):
    r=len(s)-1;G=[[1]];D=[1]*(r+1)
    for j in range(1,r+1):
        for i in range(j):D[i]*=comb(s[j]-s[i]-1,s[j]-s[j-1]-1)
        p=[D[0]*z for z in Z(j-1)]
        for i in range(1,j-1):
            m=comb(s[j],s[i])*D[i]
            for k,v in enumerate(Z(j-i-2)):
                for l,f in enumerate(G[i]):p[k+l+1]+=m*v*f
        G.append(p)
    return G[-1]
@cache
def parts(n,k=1):
    if n==0:return ((),)
    return tuple((j,)+p for j in range(k,n+1) for p in parts(n-j,j))
def pols(n,r):
    for seq in combinations(range(2,n-1),r-3):
        prefix=(0,1,*seq);u=prefix[-1];d=n-u
        G={}
        for i in range(1,d):
            m=factorial(i)*factorial(d-i)
            G[i]=[m*f for f in flag((*prefix,u+i,n))]
        for part in parts(d):
            if len(part)>1:yield [sum(G[i][j] for i in part) for j in range(len(G[1]))]
ts=time.monotonic()
for n in range(15,21):
    for r in range(5,min(n,14)+1):
        a=[]
        for p in pols(n,r):
            roots=np.roots(p[::-1])
            if any(abs(v.imag)>1e-8 for v in roots):a=None;break
            a.append(sorted(-roots.real))
        if a is None:print(n,r,'bad single');continue
        L=np.min(a,axis=0);U=np.max(a,axis=0);score=min(L[1:]/U[:-1])
        print(n,r,round(score,3),end='; ',flush=True)
        if time.monotonic()-ts>145:break
    print(flush=True)
    if time.monotonic()-ts>145:break
```
