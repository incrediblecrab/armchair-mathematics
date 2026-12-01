```python
from math import comb, log
from functools import lru_cache
from itertools import product, accumulate
import random, numpy as np
from sympy import Poly, Symbol

@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# PG over F_q, represented over a rational function extension. Quotient
# by independent generic vectors, m_i of them in the prefix ending at
# block i. Block sizes n_i. Test closure by the largest tight prefix.
def profile(ns,ms,q):
    ids=[]; ranks=[]; counts=[]
    for a in product(*(range(n+1) for n in ns)):
        deficiency=0; last=0; slack=0; t=0
        for n,m,u in zip(ns,ms,a):
            slack+=n-u;t+=m
            if t-slack>=deficiency:
                deficiency=t-slack;last=slack
        if last:continue
        d={}
        for i,b in enumerate(ids):
            if all(y<=x for x,y in zip(a,b)):
                e=z=0;c=1
                for x,y in zip(a,b):
                    e+=z*y;z+=x-y;c*=ga(x,y,q)
                d[i]=c*q**e
        ids.append(a);ranks.append(sum(a)-deficiency);counts.append(d)
    return list(zip(ranks,counts))

def get(A):
    fs=[[1]]
    for r,c in A[1:]:
        diff=[0]*(r+2)
        for i,z in c.items():
            d=r-A[i][0]; m=(-1 if d%2==0 else 1)*z
            for k,v in enumerate(fs[i]):
                a=m*v;diff[k]+=a;diff[k+d+1]-=a
        fs.append(list(accumulate(diff[:-1])))
    h=fs[-1][:]
    for i,z in A[-1][1].items():
        m=(-1)**(r-A[i][0])*z
        for k,v in enumerate(fs[i]): h[k]+=m*v
    assert h[0]==0 and h[1:]==h[:0:-1]
    h=h[1:];d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*k,j-k) for k,v in enumerate(g)))
    return h,g

def score(g):
    if len(g)<3:return 100
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    v=[np.exp(log(a)+i*s-log(g[0])) for i,a in enumerate(g)]
    roots=np.roots(v[::-1])
    if max(abs(x.imag/x) for x in roots)>1.e-6:return -max(abs(x.imag/x) for x in roots)
    return min(np.diff(np.sort(np.log(abs(roots)))))

random.seed(276);best={}
for _ in range(1600):
    b=random.randint(2,4);ns=[random.randint(2,7) for _ in range(b)]
    ms=[random.randrange(n) for n in ns]
    r=sum(ns)-sum(ms)
    if not 5<=r<=19:continue
    q=random.choice([2,4,11,101,1009])
    A=profile(ns,ms,q)
    h,g=get(A);s=score(g)
    if r not in best or s<best[r][0]:best[r]=(float(s),ns,ms,q)
    if s<0:
        f=Poly.from_list(g[::-1],Symbol('t'))
        if sum(m for _,m in f.intervals())<f.degree():
            print("FOUND",ns,ms,q,r,h,g);break
else:print(best)
```
