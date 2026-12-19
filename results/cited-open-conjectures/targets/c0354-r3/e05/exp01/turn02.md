```python
from math import comb
from itertools import accumulate
from collections import Counter
from functools import lru_cache
import numpy as np

def S(d,k):
    return sum(comb(d,j) for j in range(k+1))

U = np.array([[0, *accumulate((w >> h) & 1 for h in range(9))] for w in range(512)], dtype=np.int16)
K = np.maximum.reduce([U[:,h,None] + U[None,:,h] - h for h in range(10)])
types = [(a,d-a) for d in range(4) for a in range(d+1)]
vs = [(a,w,b) for a,b in types for w in range(512)
      if K[w,w] >= max(2*a,2*(int(U[w,9])+b)-9)]
B = [(i,(1 << (2*i+t))-1,4-i) for i in range(5) for t in (0,1)]
a,w,b = np.array(vs).T
end = U[w,9]+b
ok = (K[w[:,None],w] >= np.maximum(a[:,None]+a,end[:,None]+end-9))
bad = ~ok
assert not bad.diagonal().any()
def bits(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def case_rows():
    return [np.ones(len(vs),bool)] + [
        K[w,v] >= np.maximum(a+e,end+int(U[v,9])+f-9) for e,v,f in B]
cases = case_rows()
T = [[S(t+2*i,i) for i in range(5)] for t in range(700)]
C = [[comb(t,i) for i in range(5)] for t in range(700)]
ncat = [np.array([np.sum(row & (a==e) & (b==f)) for e,f in types]).tolist() for row in cases]
jobs = []
for p in range(1,700):
    for q in range(p,700):
        P = 2*max(T[p][i]*T[q][4-i] for i in range(5))
        bw = [C[p][i]*C[q][4-i] for i in range(5)]
        W = 512+260*(p+q)+92*comb(p+q,2)+20*comb(p+q,3)
        if W+max(bw) <= P:
            continue
        wt = tuple(C[p][e]*C[q][f] for e,f in types)
        for k,counts in enumerate(ncat):
            pinned = 0 if k==0 else bw[(k-1)//2]
            if (k==0 or pinned) and sum(x*y for x,y in zip(wt,counts))+pinned>P:
                jobs.append((p,q,k,P,pinned,wt))
print("jobs",len(jobs),flush=True)

# For each distinct weight threshold, partition its active vertices into
# mutually conflicting classes. A compatible family takes at most one per class.
def layer_jobs(jobs):
    out = []
    for p,q,k,P,pinned,wt in jobs:
        levels = sorted(set(wt)-{0})
        layers = tuple((hi-lo,sum(1<<j for j,x in enumerate(wt) if x>=hi))
                       for lo,hi in zip([0]+levels,levels))
        out.append((p,q,k,P,pinned,layers))
    return out
lj = layer_jobs(jobs)
needed = sorted({(k,m) for p,q,k,P,pinned,layers in lj for dt,m in layers})
print("distinct unweighted layer graphs",len(needed),flush=True)
rng = np.random.default_rng(413)
ub = {}
for k in range(11):
    ix = np.flatnonzero(cases[k])
    sub = bad[np.ix_(ix,ix)]
    deg = sub.sum(axis=1)
    for rep in range(6):
        order = np.lexsort((rng.random(len(ix)),deg)) if rep==0 else np.argsort(
            deg*(1 if rep<4 else 0)+rng.random(len(ix))*(20 if rep==1 else 120 if rep==2 else 350))
        perm = ix[order]
        adj = [bits(r) for r in bad[np.ix_(perm,perm)]]
        masks = [bits((a[perm]==e)&(b[perm]==f)) for e,f in types]
        for kk,m in needed:
            if kk!=k: continue
            remaining = sum(s for j,s in enumerate(masks) if (m>>j)&1)
            count = 0
            limit = ub.get((k,m),len(vs)+1)
            while remaining and count<limit:
                cand = remaining
                while cand:
                    v = cand & -cand
                    remaining ^= v
                    cand &= adj[v.bit_length()-1]
                count += 1
            ub[k,m] = min(count,limit)
unres = []
for p,q,k,P,pinned,layers in lj:
    h = pinned + sum(dt*ub[k,m] for dt,m in layers)
    if h>P: unres.append((p,q,k,h-P,P))
print("unresolved after exact layer-cover bounds, by boundary case:",sorted(Counter(x[2] for x in unres).items()))
print("distinct unresolved pairs:",len({x[:2] for x in unres}))
print("unresolved with p>=2, largest q and largest excess:",max((x[1] for x in unres if x[0]>=2),default=None),
      max((x[3] for x in unres if x[0]>=2),default=None))
print("first 45 unresolved jobs:",unres[:45])
```
