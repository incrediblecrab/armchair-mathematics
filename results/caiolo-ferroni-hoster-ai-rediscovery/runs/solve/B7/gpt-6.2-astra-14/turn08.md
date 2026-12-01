```python
from math import comb, log
from fractions import Fraction
from itertools import product, accumulate
from functools import lru_cache
import random, numpy as np
from sympy import Poly, Symbol

@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Parallel connection ("book") of projective geometries with common
# projective flat of vector dimension t. A flat is specified by one
# subspace in each page, all meeting the spine in the same subspace.
# For t=1 we may use differing page fields (abstract parallel connection).
def book(t,ns,qs,r):
    top=(t,*ns)
    ids=[a for a in product(*(range(n+1) for n in top)) if sum(a)<r]+[top]
    R=[]; C=[]
    for j,a in enumerate(ids):
        z,*u=a;d={}
        for i,b in enumerate(ids[:j]):
            if any(y>x for x,y in zip(a,b)):continue
            w,*v=b;c=ga(z,w,qs[0])
            for n,k,q in zip(u,v,qs):
                c*=ga(n,k,q)*q**((z-w)*k)
            d[i]=c
        R.append(min(sum(a),r)); C.append(d)
    return list(zip(R,C))

def gamma(A):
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

random.seed(2605);best={}
for _ in range(1350):
    t=random.choice([1,1,1,2,3,4,5])
    ns=[random.randrange(1,8) for j in range(random.choice([2,2,2,3]))]
    if t+sum(ns)<5:continue
    primes=[2,5,11,101,1009,65537]
    qs=[random.choice(primes) for _ in ns] if t==1 else [random.choice(primes)]*len(ns)
    r=random.randint(5,t+sum(ns))
    h,g=gamma(book(t,ns,qs,r));s=score(g)
    if r not in best or s<best[r][0]:best[r]=(float(s),t,ns,qs)
    if s<0:
        f=Poly.from_list(g[::-1],Symbol('t'))
        if sum(m for _,m in f.intervals())<f.degree():
            print("FOUND",t,ns,qs,r,h,g);break
else: print(best)
```
