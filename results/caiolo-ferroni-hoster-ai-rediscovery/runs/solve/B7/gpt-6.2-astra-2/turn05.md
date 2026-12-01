```python
# Truncated sums of homogeneous geometries. A proper flat is a tuple of
# independent component flats, hence all of its lower flag data factor by type.
import numpy as np, sympy as sp, random, math
from functools import lru_cache as memo
from itertools import product
from math import comb
from collections import Counter
@memo(None)
def fib(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@memo(None)
def gaussian(r,k,q):
    if k==0 or k==r:return 1
    return gaussian(r-1,k-1,q)+q**k*gaussian(r-1,k,q)
# A type (r,w) specifies rank and uniform number of j-flats in every i-flat.
# PG, affine, free, uniform, and Dowling lattices can instead be mixed via
# a generalized array W (Whitney numbers W_ij).
def geom(r,q,kind):
    W=[[1]]
    for i in range(1,r+1):
        if kind=='P':w=[gaussian(i,j,q) for j in range(i+1)]
        if kind=='A':w=[1]+[q**(i-j)*gaussian(i-1,j-1,q) for j in range(1,i+1)]
        if kind=='U':w=[comb(i if i<r else q,j) for j in range(i)]+[1]
        W.append(w)
    return W
def rr(h):
    if len(h)<3:return True
    if len(h)==3:return h[1]*h[1]>=4*h[0]*h[2]
    s=(math.log(h[0])-math.log(h[-1]))/(len(h)-1)
    l=[math.log(x)+i*s for i,x in enumerate(h)]
    roots=np.roots([math.exp(x-max(l)) for x in l[::-1]])
    if all(abs(z.imag)<1e-6*max(1e-50,abs(z)) for z in roots):return True
    p=sp.Poly.from_list(h[::-1],sp.Symbol('t')).sqf_part()
    return p.count_roots()==p.degree()
def scan(factors,cap):
    ws=[geom(*p) for p in factors]
    ranks=[len(w)-1 for w in ws]
    types=sorted((sum(t),t) for t in product(*(range(r+1) for r in ranks)) if sum(t)<=cap)
    # Store F on all lower types. Compute H of all full truncations by
    # allowing an artificial top above all lower types of eligible rank.
    fs={}; total=[[0]*(j//2+1) for j in range(cap+1)]
    for k,t in types:
        if not k:
            fs[t]=[1];total[0]=[1];continue
        a=[0]*(k//2+1)
        for u in product(*(range(i+1) for i in t)):
            d=k-sum(u)
            if not d:continue
            n=math.prod(w[i][j] for i,j,w in zip(t,u,ws))*(-1)**(d+1)
            for i,x in enumerate(fs[u]):
                for j,y in enumerate(fib(d)):a[i+j]+=n*x*y
        fs[t]=a
        n=math.prod(w[r][j] for r,j,w in zip(ranks,t,ws))
        for i,x in enumerate(a):total[k][i]+=n*x
    best=(1e100,None)
    for k in range(5,min(sum(ranks),cap+1)+1):
        b=[0]*((k-1)//2+1)
        for j in range(k):
            d=k-j
            for i,x in enumerate(total[j]):
                for l,y in enumerate(fib(d-1)):b[i+l]+=(-1)**(d+1)*x*y
        if not rr(b):print("FOUND",factors,k,b,flush=True);return False
        for i in range(1,len(b)-1):
            rat=b[i]**2/(b[i-1]*b[i+1])*i*(len(b)-i-1)/((i+1)*(len(b)-i))
            if rat<best[0]:best=(rat,(k,i))
    return best
random.seed(7428)
best=(50,None)
for it in range(1400):
    m=random.choices([2,3,4],weights=[10,4,1])[0]
    f=[]
    for j in range(m):
        r=random.randint(2,12 if m==2 else 6)
        kind=random.choice(['P','P','A','U'])
        q=random.choice([2,5,101,10007,10**9+7])
        if kind=='U':q=max(r,q)
        f.append((r,q,kind))
    ans=scan(f,min(sum(r for r,_,_ in f),15 if m==2 else 11))
    if not ans:break
    if ans[0]<best[0]:best=(ans[0],(f,ans[1]))
    if (it+1)%200==0:print(it+1,best,flush=True)
```

