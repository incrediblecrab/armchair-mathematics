```python
from functools import lru_cache as memo
from math import comb
from fractions import Fraction
import numpy as np
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**k*comb(j-k,k) for k in range(j//2+1)]
def convadd(g,b,c,f):
    for i,x in enumerate(b):
        for j,y in enumerate(c):g[i+j]+=f*x*y
@memo(None)
def booleanF(j):
    if not j:return (1,)
    g=[0]*(j//2+1)
    for i in range(j):
        convadd(g,booleanF(i),C(j-i),(-1)**(j-i+1)*comb(j,i))
    return tuple(g)
# counts of j-subsets spanning a d-dimensional projective space
@memo(None)
def span(d,j,q):
    if d>j:return 0
    return sum((-1)**(d-i)*q**comb(d-i,2)*ga(d,i,q)*comb((q**i-1)//(q-1),j) for i in range(d+1))
def calc(m,k,q,r,aug):
    g=[0]*((r-1+aug)//2+1)
    for j in range(r):
        N=sum(ga(m,d,q)*span(d,j,q) for d in range(max(0,j-k+1),min(j,m)+1))
        if k==0 and j==0:N=0
        T=[(N,booleanF(j))]
        d=j-k
        if d>=0 and (q**d-1)//(q-1)>=j:
            T.append((ga(m,d,q),calcF(d,k,q,j) if j else (1,)))
        for n,b in T:
            if n:convadd(g,b,C(r-j-1+aug),(-1)**(r-j+1)*n)
    return tuple(g)
calcF=memo(None)(lambda m,k,q,j:calc(m,k,q,j,1))
def gap(g):
    if g[-1]==0:return 10000
    v=np.roots([float(Fraction(t,g[0])) for t in reversed(g)])
    if max(abs(x.imag)/(abs(x.real)+1e-100) for x in v)>1e-6:return -1
    v=sorted(abs(i.real) for i in v)
    return min(b/a for a,b in zip(v,v[1:]))
best={}
for m in range(3,27):
    for q in (2,3,7,64,1024):
        for k in (0,1,2,3,4,5,7,10):
            for r in set([m+k-1,m+k,(m+k)//2, m]):
                if r<5 or r>(q**m-1)//(q-1) or r>28:continue
                for a in (0,1):
                    g=calc(m,k,q,r,a);s=gap(g)
                    if s<0 or min(g)<=0:
                        print('suspect',m,q,k,r,a,g,flush=True)
                        raise SystemExit
                    if s<best.get((r,a),(100000,))[0]:best[r,a]=(s,m,k,q)
for r in (5,8,11,15,20,24,28):print(r,best.get((r,0)),best.get((r,1)))
```
