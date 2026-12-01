```python
# Paving matroids: start with U(r,n), and group (r-1)-subsets into
# hyperplanes. Even allow fractional block designs as a search relaxation.
import math, random, numpy as np, sympy as sp, time
from functools import lru_cache as memo
from math import comb
@memo(None)
def Euler(j):
    if j<=1:return (1,)
    p=Euler(j-1)
    return tuple((i+1)*(p[i] if i<len(p) else 0)+(j-i)*(p[i-1] if i else 0) for i in range(j))
@memo(None)
def coeff(r,n,s):
    # All blocks size s; scaled by C(s,r-1), to clear the formal multiplicity.
    A=[0]*r
    for j in range(r-1):
        m=(comb(n,r-1)*comb(s,j)*comb(s-j-1,r-2-j)-
           comb(s,r-1)*comb(n,j)*comb(n-j-1,r-2-j))
        if not j:A[0]+=m
        for i,v in enumerate(Euler(j)):
            for k in range(1,r-j):A[i+k]+=v*m
    assert A==A[::-1]
    G=[]
    for i in range((r-1)//2+1):
        G.append(A[i]-sum(b*comb(r-1-2*k,i-k) for k,b in enumerate(G)))
    return tuple(G)
start=time.time();best=(1000,None);rng=random.Random(7413)
for it in range(18000):
    r=rng.randint(5,22); n=rng.choice([r+3,2*r,5*r,r*r,500,7000])
    # Fisher/packing constraints, beyond block capacity, are not imposed.
    # Avoid the degenerate formal designs with negative gamma coefficients.
    s1=rng.randint(r-1,n-1);s2=rng.choice([r-1,r,r+1])
    u=coeff(r,n,s1);v=coeff(r,n,s2)
    num=rng.randint(0,100);den=100
    a=[num*b*comb(s2,r-1)+(den-num)*c*comb(s1,r-1) for b,c in zip(u,v)]
    if min(a)<=0:continue
    d=len(a)-1;sc=(a[0]/a[-1])**(1/d)
    R=np.roots([b/a[0]*sc**i for i,b in enumerate(a)][::-1])
    if max(abs(x.imag) for x in R)>1e-6:
        print('formal candidate',r,n,s1,s2,num,'constant/last',a[0],a[-1]);break
    R=sorted(abs(R));sep=min(math.log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=sep,(r,n,s1,s2,num)
else: print('no paving candidate in relaxed sweep; closest',best)
print('time',round(time.time()-start,1))
```
