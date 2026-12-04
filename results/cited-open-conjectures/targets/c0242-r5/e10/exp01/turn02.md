```python
from math import isqrt, comb
from bisect import bisect_left
from collections import Counter
import numpy as np

n, end = 8213, 4092
ts = range(35, end+1)
# The three branches are (constant seed, actual value at first deviation).
cases = ((0,1), (1,0), (1,-1))
alive = np.zeros((3,end+1), dtype=bool)
alive[:,35:] = True
alive[:,2054] = False  # a2054=a2053 by the exact 2053 equation for all three seeds
b, h = [1], [0,-1]
for k in range(end):
    b.append(-b[-1]*(n-k)//(k+1))
for k in range(1,end):
    h.append(-h[-1]*(n-1-k)//k)
assert sum(b) == comb(n-1,end) > 0
print("No deviation: zero vector or B.a=+/-C(8212,4092), nonzero.")
# Merge equal coordinates, so even the straddling branch at t=2053 is exact.
for w in (b,h):
    w[2053] += w[2054]
    w[2054] = 0

primes = [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
R = [n-p for p in reversed(primes) if p>n//2]
def gaps():
    for t in ts:
        j = bisect_left(R,t)
        yield t, min(R[j],end)-t if j<len(R) else end-t

def add(X,v,q):
    return np.concatenate(((X-v)%q,X,(X+v)%q))
def keys(X,q):
    return X[:,0]*q+X[:,1]
zero = np.zeros((1,2),dtype=np.int64)
LIMIT, HALF = 18, 9

def sieve(q,ks,ww):
    # At t in a gap of the support, the suffix has no prescribed value.
    # At an active site t, solve for the suffix strictly after t instead.
    start=max(0,len(ks)-LIMIT-1)
    if len(ks) and ks[start]>34 and not alive[:,ks[start]:].any():
        return
    total=ww.sum(axis=0)%q
    prev=end+1
    right=zero
    left=zero
    rk=np.array([0,q*q],dtype=np.int64)
    def possible(target):
        query=keys((target-left)%q,q)
        ix=np.searchsorted(rk,query)
        return np.any(rk[ix]==query)
    for count in range(min(LIMIT+1,len(ks))+1):
        j=len(ks)-1-count
        k=int(ks[j]) if j>=0 else -1
        g0=max(35,k+1)
        if g0<prev and alive[1:,g0:prev].any() and not possible(-total):
            alive[1:,g0:prev]=False
        # The zero seed always admits the zero suffix if t is in a gap.
        if k<35:
            break
        v=ww[j]
        total=(total-v)%q
        for z,(c,y) in enumerate(cases):
            if alive[z,k] and not possible(-c*total-y*v):
                alive[z,k]=False
        if count==LIMIT:
            break
        if count<HALF:
            right=add(right,v,q)
            rk=np.r_[np.unique(keys(right,q)),q*q]
        else:
            left=add(left,v,q)
        prev=k

power=set()
for p in primes:
    q=p*p
    while q<=n:
        power.add(q)
        q*=p
stages=[("descending primes >4106",[p for p in reversed(primes) if p>4106]),
        ("remaining primes",[p for p in reversed(primes) if p<=4106]),
        ("prime powers",sorted(power,reverse=True))]
for label,qs in stages:
    for q in qs:
        W=np.array([(u%q,v%q) for u,v in zip(b,h)],dtype=np.int64)
        joint=np.flatnonzero(W.any(axis=1))
        sieve(q,joint,W[joint])
        for col in (0,1):
            ks=np.flatnonzero(W[:,col])
            if not np.array_equal(ks[-LIMIT-2:],joint[-LIMIT-2:]):
                ww=W[ks].copy()
                ww[:,1-col]=0
                sieve(q,ks,ww)
    print(label, "surviving t counts by (seed,first value):",
          list(zip(cases,alive.sum(axis=1).tolist())),flush=True)

for z,case in enumerate(cases):
    surv=[(t,g) for t,g in gaps() if alive[z,t]]
    print(case,"free sites after t at first large prime, histogram:",sorted(Counter(g for t,g in surv).items()))
    print("largest 16:",sorted(surv,key=lambda x:(-x[1],x[0]))[:16])
print("prime gaps >=26 intersecting the unknown region:",
      [(l,r,r-l) for l,r in zip(R,R[1:]) if l<end and r-l>=26])
```
