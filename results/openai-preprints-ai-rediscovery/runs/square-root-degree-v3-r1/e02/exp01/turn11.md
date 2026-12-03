```python
from math import comb
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Can a quartic have sum |a_i| >= 2? If so, select at most 16 positive
# singletons totaling >=2 (each is >=1/8), and pin the remaining coordinates
# to retain the selected signed sum. Flip negative singletons and iteratively
# pin zero singletons. The final gate has 7..16 positive singletons:
# on <=6 bits even E|sum X_i| is <2.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def raw(n):
    M = np.array([[C(n-4,k-j) for j in range(5)] for k in range(n+1)])
    cap = np.array([C(n,k) for k in range(n+1)])
    R = []
    for e in range(2):
        for h in range(2):
            for u in range(-(n-4)*e,n+1-(n-4)*e):
                for w in range(-(n-4)*h,n+1-(n-4)*h):
                    q = np.tile([e,u,0,w,h],(17,1))
                    q[:,2] = np.arange(17)-e-u-w-h
                    Y = q @ M.T
                    R.extend(map(tuple,q[((Y>=0)&(Y<=cap)).all(axis=1)].tolist()))
    return frozenset(R)

# For parent Q and child-0 profile P, (1+t)Q=P+tV fixes child 1.
def other(q,p):
    return (q[0]+q[1]-p[1],q[1]+q[2]-p[2],q[2]+q[3]-p[3],
            q[3]+q[4]-p[4],q[4])

@lru_cache(None)
def splits(n,q):
    R = raw(n-1)
    return {p:v for p in R if p[0]==q[0] and (v:=other(q,p)) in R}

# Sum over child-0 profiles of ALL coordinates.
def target(n,q):
    return np.array([(n-j)*q[j]+((5-j)*q[j-1] if j else 0) for j in range(5)])

def possible(R,n,t):
    # Test if t is in n*conv(R). Every False is certified in integers.
    if not R:
        return False
    D = np.array(R,dtype=np.int64)*n - t
    if (D.min(axis=0)>0).any() or (D.max(axis=0)<0).any():
        return False
    lp = linprog(np.zeros(D.shape[1]),A_ub=-D,b_ub=-np.ones(len(D)),
                 bounds=(None,None),method="highs")
    if lp.success:
        z = np.array([round(float(x)*(1<<32)) for x in lp.x],dtype=object)
        if min(D.astype(object) @ z)>0:
            return False
    return True

def filter_single(R,n,t):
    while R and possible(R,n,t):
        old = R
        R = [p for p in R if possible(old,n-1,t-p)]
        if len(R)==len(old):
            return R
    return []

for n in range(7,17):
    stats = Counter()
    survivors = []
    for q in sorted(raw(n)):
        L8 = sum((2*j-4)*v for j,v in enumerate(q))
        if L8<16: continue
        stats["raw"] += 1
        T = target(n,q)
        root = splits(n,q)
        R = filter_single([p for p in root if 1<=sum(q)-sum(p)<=L8-n+1],n,T)
        if not R: continue
        stats["single survive"] += 1
        stats["single types"] += len(R)
        # For a fixed coordinate i of type p, every j != i has a type b
        # and a common double-zero restriction w. Complete the square:
        #
        #                 j=0       j=1
        #      i=0          w       other(p,w)
        #      i=1     other(b,w)       h
        #
        # All four must be admissible integer layer profiles. Across j!=i,
        # sum b = T-p, sum w = target(n-1,p). No independence or symmetry
        # assumptions; only convexify AFTER imposing exact square compatibility.
        neighbors = {}
        for p in R:
            pp,vp = splits(n-1,p),splits(n-1,root[p])
            for b in R:
                if (b,p) in neighbors:
                    neighbors[p,b] = neighbors[b,p]
                    continue
                pb = splits(n-1,b)
                vb = splits(n-1,root[b])
                neighbors[p,b] = tuple(w for w in pp.keys() & pb.keys()
                    if pb[w] in vp and pp[w] in vb and vp[pb[w]]==vb[pp[w]])
        while R:
            old = R
            R = []
            for p in old:
                rows = [b+w for b in old for w in neighbors[p,b]]
                if possible(rows,n-1,np.r_[T-p,target(n-1,p)]):
                    R.append(p)
            R = filter_single(R,n,T)
            if len(R)==len(old): break
        if R:
            stats["pair survive"] += 1
            survivors.append((L8,q,len(R)))
    print("n",n,dict(stats),"surviving (8L,Q,#coordinate types)",survivors,flush=True)
```
