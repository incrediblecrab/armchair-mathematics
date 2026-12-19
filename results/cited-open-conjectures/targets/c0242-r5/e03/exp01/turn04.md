```python
from math import comb, gcd
from collections import Counter
from time import monotonic
from shutil import which
from importlib.util import find_spec
from bisect import bisect_left
import numpy as np
from sympy import primerange, isprime

n, h = 8197, 4098
b = [1]
for k in range(h):
    b.append(-b[-1]*(n-k)//(k+1))
z2 = [(n-2*k)**2 for k in range(h+1)]
assert n == 7*1171 and isprime(1171)
sparse = [(k,(b[k]+585)%1171-585) for k in range(h+1) if b[k]%1171]
assert sparse == [(0,1),(1171,-7),(2342,21),(3513,-35)]
from itertools import product
sol = [x for x in product((-1,0,1),repeat=4)
       if sum(y*v for y,(_,v) in zip(x,sparse))%1171==0]
assert sol == [(0,0,0,0)]
print("Exact mod-1171 projection:",sparse,sol,
      "so ALL c=1 branches are excluded",flush=True)
print("Local accelerators:",{s:which(s) for s in ("g++","fplll","gp","sage")},
      {s:bool(find_spec(s)) for s in ("numba","Cython","cysignals")},flush=True)

# Look for further unconditional zero coordinates and small island restrictions.
# Use the primitive second row as well: b_k*k*(n-k)/(n*(n-1))
# is (-1)^k binom(n-2,k-1). This is an integer row even at bad primes.
v = [x*k*(n-k)//(n*(n-1)) for k,x in enumerate(b)]
assert all(x*k*(n-k)==y*n*(n-1) for k,(x,y) in enumerate(zip(b,v)))
primes = list(map(int,primerange(2,n+1)))
A = np.array([b[k]%4099 for k in range(h+1)])
assert np.all(A==1) and sum(b)!=0
P = []
for p in primes:
    u = np.fromiter((x%p for x in b),np.int32)
    w = np.fromiter((x%p for x in v),np.int32)
    ids = np.flatnonzero((u!=0)|(w!=0))
    P.append((p,u,w,ids))

def blocks(u,v,p):
    x = np.zeros(1,np.int32)
    y = x.copy()
    for a,b1 in zip(u,v):
        x = np.concatenate(((x-a)%p,x,(x+a)%p))
        y = np.concatenate(((y-b1)%p,y,(y+b1)%p))
    return x,y

# For a row pair with few live columns, project its full ternary solution
# set onto coordinates. No solution is discarded based on sampled words.
def forced(I,u,w,p):
    m=len(I)
    a=m//2
    x,y=blocks(u[I[:a]],w[I[:a]],p)
    q,r=blocks(u[I[a:]],w[I[a:]],p)
    lk=((-x)%p)*p+(-y)%p
    rk=q*p+r
    left=np.flatnonzero(np.isin(lk,rk))
    right=np.flatnonzero(np.isin(rk,lk))
    assert len(left) and len(right)
    def zero(ids,ix):
        ans=[]
        for k in ix:
            if np.all(ids%3==1): ans.append(int(k))
            ids=ids//3
        return ans
    return zero(left,I[:a])+zero(right,I[a:])

# For each still-open first-deviation range rerun the propagation assuming
# only the zero prefix common to its members; project all primes, including
# primes below 4099, and iterate to a fixed point.
unresolved = [(189,189),(205,210),(409,414),(787,788),(915,920),
              (1251,1256),(1677,1682),(2217,2220),(2419,2424),
              (2559,2560),(2575,2582),(2641,2642),(2817,2822),
              (3051,3054),(3337,3342),(3871,3876),(3997,4004)]
def propagate(s):
    allowed=np.arange(h+1)>=s
    log=[]
    while True:
        old=int(allowed.sum())
        for p,u,w,ids in P:
            i=bisect_left(ids,s)
            # Once >24 live entries have been seen the solver isn't needed.
            live=ids[i:]
            if not len(live): continue
            live=live[allowed[live]]
            if not 1<=len(live)<=19: continue
            gone=forced(live,u,w,p)
            if gone:
                allowed[gone]=False
                log.append((p,gone))
        if old==int(allowed.sum()): return allowed,log

start=monotonic()
for s,last in [(0,0)]+unresolved:
    mask,log=propagate(s)
    ts=[i for i in range(s,last+1) if mask[i]]
    zeros=np.flatnonzero(~mask[s:])+s
    near=zeros[zeros<=last+65]
    print("s",s,"remaining t",ts,"forced zeros beyond prefix",len(zeros),
          "near block",near.tolist(),"initial derivations",log[:4],flush=True)
print("seconds",round(monotonic()-start,2))
```
