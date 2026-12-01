```python
from functools import cache
from math import comb
from fractions import Fraction
import numpy as np
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def W(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,aug=0):
    r=len(B)
    if not r:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(W(d+aug)):p[j+k]+=(-1)**d*c*b
    return tuple(p)
@cache
def core(b,a,c,s,q,Q):
    return G(a,s,q)*sum((-1)**j*q**comb(j,2)*G(a-s,j,q)*G(b-s-j,c-s-j,Q) for j in range(min(c-s,a-s)+1))
@cache
def C(b,a,h,r,q,Q):
    B=[[0]*(k//2+1) for k in range(r)]
    for c in range(min(b,r-1)+1):
        for s in range(min(c,a)+1):
            count=core(b,a,c,s,q,Q)
            if not count:continue
            for t in range(min(h,r-1-c)+1):
                m=count*G(h,t,q)*q**((a-s)*t)
                for k,v in enumerate(C(c,s,t,c+t,q,Q)[1]):B[c+t][k]+=m*v
    return top(B),top(B,1)
def test(p):
    u=Fraction(p[0],p[1])
    roots=np.sort(np.roots([float(v*u**i/p[0]) for i,v in reversed(list(enumerate(p)))]))
    if max(abs(roots.imag))>1.e-7:return -1
    return min(abs(np.diff(roots))/(1+abs(roots[:-1])))
for r in (5,6,7,8,10,12):
    best=(2,)
    for q in (2,7,64):
        for e in (2,3,7):
            Q=q**e
            for n in range(r,r+3):
                for b in range(2,n):
                    for a in range(1,b+1):
                        z=(b,a,n-b,r,q,Q)
                        p=C(*z)[0];v=test(p)
                        if v<best[0]:best=v,z
                        if v<0:
                            print("candidate",z,p,flush=True);quit()
            C.cache_clear()
    print(r,best,flush=True)
```
