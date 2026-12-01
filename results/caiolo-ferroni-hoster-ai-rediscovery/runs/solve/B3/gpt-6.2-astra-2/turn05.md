```python
from functools import lru_cache as memo
from math import comb, log
from collections import Counter
import numpy as np, random
random.seed(730)
# Expressions for matroids built by coning, direct sum and truncation.
Z=(0,)
def C(M,q):return (1,q,M)
def T(M,r):return (2,r,M) if r<rk(M) else M
def S(A,B):
    if A==Z:return B
    if B==Z:return A
    return (3,min(A,B),max(A,B))
@memo(None)
def rk(M):
    if M==Z:return 0
    if M[0]==1:return 1+rk(M[2])
    if M[0]==2:return M[1]
    return rk(M[1])+rk(M[2])
@memo(None)
def lower(M):
    ans=Counter({M:1})
    if M==Z:return ans
    u,a,b=M
    if u==1:
        for F,n in lower(b).items():
            ans[F]+=a**rk(F)*n
            if F!=b:ans[C(F,a)]+=n
    if u==2:
        for F,n in lower(b).items():
            if rk(F)<a:ans[F]+=n
    if u==3:
        for F,n in lower(a).items():
            for G,m in lower(b).items():
                if F!=a or G!=b:ans[S(F,G)]+=m*n
    return ans
@memo(None)
def br(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@memo(None)
def polys(M):
    r=rk(M)
    if r==0:return (1,),(1,)
    f=[0]*(r//2+1);h=[0]*((r-1)//2+1)
    for L,n in lower(M).items():
        if L==M:continue
        d=r-rk(L);g=polys(L)[0]
        for j,c in enumerate(g):
            v=(-1)**(d+1)*n*c
            for z,k in enumerate(br(d)):f[z+j]+=v*k
            for z,k in enumerate(br(d-1)):h[z+j]+=v*k
    return tuple(f),tuple(h)
def score(h):
    if len(h)<3:return 1e5
    k=len(h)-1;s=(log(h[0])-log(h[-1]))/k
    v=[np.exp(log(c)-log(h[0])+i*s) for i,c in enumerate(h)]
    roots=np.roots(v[::-1])
    if max(abs(roots.imag)/(1e-14+abs(roots)))>1e-6:return -1
    return min(np.diff(sorted(np.log(abs(roots)))))
def go(A,qs):
    for q in qs:A=C(A,q)
    return A
best={}
for it in range(2500):
    r=random.randrange(5,12);k=random.randrange(1,r)
    q=random.choice([2,4,16,256,65536])
    a=go(Z,sorted(random.choices([1,2,q],k=k)))
    b=go(Z,sorted(random.choices([1,2,q],k=random.randrange(1,r-k+2))))
    M=S(a,b)
    M=T(M,random.randrange(max(1,rk(M)-3),rk(M)+1))
    M=go(M,random.choices([1,q,q*q],k=max(0,r-rk(M))))
    for m in range(2):
        R=rk(M);h=polys(M)[1];s=score(h)
        if R not in best or s<best[R][0]:best[R]=(s,M,h)
        if s<0:print('candidate',M,h);raise SystemExit
        if rk(M)>4:M=T(M,rk(M)-1)
    if it%20==0:lower.cache_clear();polys.cache_clear();rk.cache_clear()
print([(r,round(s,6)) for r,(s,M,h) in sorted(best.items())])
```

