```python
from math import comb
from fractions import Fraction
from functools import cache
import numpy as np, random
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def N(j,q):return j if q==1 else (q**j-1)//(q-1)
@cache
def full(j,i,q):
    if j>i:return 0
    return comb(N(j,q),i)-sum(G(j,s,q)*full(s,i,q) for s in range(j))
@cache
def viable(n,q,h,i,k):
    if min(h,i)<i-k+1:return 0
    return comb(N(n,q),i)-sum(G(n,s,q)*full(s,i,q) for s in range(max(0,i-k+1)))
@cache
def w(d):return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,aug=0):
    r=len(B)
    if not r:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(w(d+aug)):p[j+k]+=(-1)**d*c*b
    return tuple(p)
@cache
def C(n,q,p,m,s,h,r):
    B=[[0]*(k//2+1) for k in range(r)]
    def inc(i,c,vec):
        for j,a in enumerate(vec):B[i][j]+=a*c
    for i in range(min(r,p)):
        for j in range(min(r-i-1,N(m,s))+1):
            c=G(n,i,q)*viable(m,s,h,j,p-i)
            if c:inc(i+j,c,C(i,q,i,j,1,j,i+j)[1])
    for j in range(min(r-p,h+1)):
        inc(p+j,G(m,j,s),C(n,q,p,j,s,j,p+j)[1])
    return top(B),top(B,1)
def test(p):
    u=Fraction(p[0],p[1])
    roots=np.sort(np.roots([float(v*u**i/p[0]) for i,v in reversed(list(enumerate(p)))]))
    if max(abs(roots.imag))>1.e-7:return -1
    return min(abs(np.diff(roots))/(1+abs(roots[:-1])))
random.seed(1124)
for r in (5,6,7,8,9,10,12,16,20):
    best=(2,)
    for _ in range(1100):
        p=random.randrange(1,r)
        h=random.randrange(r-p,r+1)
        q=random.choice([1,1,2,7,64,1024])
        s=random.choice([1,1,2,7,64,1024])
        n=p+random.choice([0,2,4,8] if q>1 else [0,2,8,64,4096])
        m=h+random.choice([0,2,4,8] if s>1 else [0,2,8,64,4096])
        z=n,q,p,m,s,h,r
        a=C(*z)[0];v=test(a)
        if v<best[0]:best=v,z
        if v<0:print("candidate",z,a,flush=True);quit()
    print(r,best,flush=True)
```

