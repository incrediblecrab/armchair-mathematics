```python
from math import comb
from functools import cache
from collections import Counter
import numpy as np

H = 14
@cache
def S(d,r):
    return sum(comb(d,j) for j in range(r+1))
def product(p,q):
    return max(S(p+2*i,i)*S(q+14-2*i,7-i) for i in range(8))

caps0 = ((16384,), (6476,), (3473,2046), (1471,880),
         (470,299,259), (106,79,63), (15,13,11,9))
slices = [(a,j-a) for j in reversed(range(7)) for a in range(j+1)]
caps = np.array([caps0[a+b][min(a,b)] for a,b in slices], dtype=np.int64)
params, weights, Ps = [], [], []
for p in range(2,99):
    for q in range(p,145):
        w = [comb(p,a)*comb(q,b) for a,b in slices]
        P = product(p,q)
        if sum(int(c)*x for c,x in zip(caps,w)) > P:
            params.append((p,q)); weights.append(w); Ps.append(P)
assert len(params) == 6508
W = np.array(weights,dtype=np.int64)
P = np.array(Ps,dtype=np.int64)
pq = np.array(params)
assert max(sum(row)*16384 for row in weights) < 2**63

mids = np.arange(1<<14)
pref = np.array([[(int(u)&((1<<h)-1)).bit_count() for h in range(15)]
                 for u in mids],dtype=np.int16)
k = pref[:,-1]
peak = (2*pref-np.arange(15)).max(axis=1)
types, us, offsets = [], [], [0]
for g,(a,b) in enumerate(slices):
    legal = np.flatnonzero((peak>=2*a)&(peak>=2*k+2*b-14))
    us.extend(legal.tolist()); types.extend([g]*len(legal)); offsets.append(len(us))
u = np.array(us)
G = np.array(types)
A,B = np.array(slices,dtype=np.int16)[G].T
V = pref[u]
K = V[:,-1]
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
full = (1<<len(u))-1
sm = [(1<<(r-l))-1 for l,r in zip(offsets,offsets[1:])]
def counts(mask):
    return np.minimum(caps, [((mask>>l)&s).bit_count() for l,s in zip(offsets,sm)])

pre, suf = [], []
for h in range(15):
    l = V[:,h]-A
    r = 14-h-K+V[:,h]-B
    pre.append([bits(l>=z) for z in range(22)])
    suf.append([bits(r>=z) for z in range(22)])
@cache
def compat(i):
    x,y = int(A[i]),int(B[i])
    U = V[i].tolist()
    k = U[-1]
    left = right = 0
    for h,v in enumerate(U):
        left |= pre[h][h+x-v]
        right |= suf[h][y+k-v]
    out = left & right
    assert (out>>i)&1
    return out

splits = [bits((V[:,2*i]>=A+i)&(K-V[:,2*i]+B<=7-i)) for i in range(8)]
end = offsets[sum(a+b>=5 for a,b in slices)]
for i in range(0,end,17):
    m = (V+(V[i]-np.arange(15))).max(axis=1)
    assert compat(i) == bits((m>=A+A[i])&(m>=K+K[i]+B+B[i]-14))

# Classify by the first occupied degree-6/5 profile, or by avoiding all of them.
# An entire branch contained in any one product split needs no weight bound.
order = sorted(range(end),key=lambda i:(-int(A[i]+B[i]),compat(i).bit_count(),i))
remaining = full
worst = np.zeros(len(P),dtype=np.int64)
open_by_degree = {j:np.zeros(len(P),dtype=bool) for j in [5,6]}
branches = Counter()
for i in order:
    j = int(A[i]+B[i])
    assert (remaining>>i)&1
    mask = remaining & compat(i)
    remaining ^= 1<<i
    if any(not (mask & ~s) for s in splits):
        branches[j,"contained"] += 1
        continue
    bound = W @ counts(mask)
    possible = (pq[:,0]>=A[i]) & (pq[:,1]>=B[i])
    worst = np.maximum(worst, np.where(possible,bound,0))
    open_by_degree[j] |= possible & (bound>P)
    branches[j,"open" if np.any(possible & (bound>P)) else "closed"] += 1
tail = W @ counts(remaining)
worst = np.maximum(worst,tail)
live = np.flatnonzero(worst>P)
print("vertices",len(u),"near-boundary vertices",end,"branch counts",dict(branches))
for label, mask in [(6,open_by_degree[6]),(5,open_by_degree[5]),("no degree 5/6",tail>P),("union",worst>P)]:
    ids = np.flatnonzero(mask)
    print(label, "surviving parameter pairs", len(ids), "max p,q",
          pq[ids].max(axis=0).tolist() if len(ids) else None)
print("first open bounds (p,q,P,conditional upper,tail upper)",
      [(params[i],int(P[i]),int(worst[i]),int(tail[i])) for i in live[:20]])
print("survivor frontier (p,number,max q)",
      [(p,len(qs),max(qs)) for p in sorted(set(pq[live,0].tolist()))
       if (qs:=pq[live][pq[live,0]==p,1].tolist())])
```
