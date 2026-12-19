```python
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
H = 11
types = [(a,j-a) for j in range(5) for a in range(j+1)]
def S(d,k):
    return sum(comb(d,j) for j in range(k+1))
def one(t):
    return 2048 if not t else 2*S(10,(10-t)//2)
N = [2048,1124,464,134,24]
caps = [min(N[a+b],one(2*a)*one(2*b)//2048) for a,b in types]

# Regenerate all survivors in the range certified in run 1; no files carried over.
jobs, raw = [], []
for q in range(2,91):
    for p in range(2,q+1):
        P = 2*max(S(p+2*i,i)*S(q+2*(5-i),5-i) for i in range(6))
        w = [comb(p,a)*comb(q,b) for a,b in types]
        if sum(x*y for x,y in zip(caps,w))>P:
            jobs.append((p,q,P))
            raw.append(w)
assert len(jobs)==2805

# Collapse vertices with identical OPEN conflict neighborhoods. All vertices
# in one class are mutually compatible and have the same external conflicts.
words = np.arange(2048,dtype=np.int16)
pc = np.array([u.bit_count() for u in range(2048)],dtype=np.int8)
height = np.zeros((2048,2048),dtype=np.int8)
for h in range(1,12):
    f = pc[words & (2**h-1)]
    np.maximum(height,f[:,None]+f[None,:]-h,out=height)
prof = [(a,u,b,t) for t,(a,b) in enumerate(types) for u in range(2048)
        if height[u,u]>=max(2*a,2*(int(pc[u])+b)-H)]
aa,uu,bb,tt = np.array(prof,dtype=np.int16).T
right = pc[uu]+bb
def conflicts(v,idx):
    return height[uu[v],uu[idx]] < np.maximum(aa[v]+aa[idx],right[v]+right[idx]-H)
def pack(arr):
    return np.packbits(arr,bitorder="little").tobytes()
groups = {}
allidx = np.arange(len(prof))
for v in range(len(prof)):
    row = conflicts(v,allidx)
    assert not row[v]
    groups.setdefault(pack(row),[]).append(v)
members = list(groups.values())
rep = np.array([g[0] for g in members])
Q = len(rep)
E = np.array([conflicts(v,rep) for v in rep])
assert np.array_equal(E,E.T) and not E.diagonal().any()
deg = E.sum(axis=1).tolist()
mult = np.array([np.bincount(tt[g],minlength=15) for g in members],dtype=np.int64)
print("profiles, quotient, mixed-type groups:",len(prof),Q,
      int(((mult>0).sum(axis=1)>1).sum()),flush=True)
print("conflict degree min/median/max:",min(deg),np.median(deg),max(deg),flush=True)

W = mult @ np.array(raw,dtype=np.int64).T
Pvec = np.array([P for p,q,P in jobs],dtype=np.int64)
full = (1<<Q)-1
def reorder(order):
    idx = np.array(order)
    return [int.from_bytes(pack(E[v,idx]),"little") for v in order]
def classes(order,edges):
    avail = full
    while avail:
        part = []
        cand = avail
        while cand:
            bit = cand & -cand
            v = bit.bit_length()-1
            part.append(order[v])
            avail ^= bit
            cand &= edges[v] & avail
        yield part
def order_for(w,mode):
    if mode==0:
        return sorted(range(Q),key=lambda v:(-int(w[v]),deg[v],v))
    return sorted(range(Q),key=lambda v:(deg[v]/max(int(w[v]),1),v))

orders = [sorted(range(Q),key=deg.__getitem__),
          sorted(range(Q),key=deg.__getitem__,reverse=True)]
for p,q in [(2,2),(4,8),(10,10),(10,25),(3,20),(25,40)]:
    w = mult @ np.array([comb(p,a)*comb(q,b) for a,b in types])
    orders.extend(order_for(w,mode) for mode in range(2))
best = W.sum(axis=0)
active = np.arange(len(jobs))
for idx,order in enumerate(orders):
    if not len(active):
        break
    part = list(classes(order,reorder(order)))
    assert sum(map(len,part))==Q
    for cl in part:
        if len(cl)>1:
            block = E[np.ix_(cl,cl)]
            assert block.sum()==len(cl)*(len(cl)-1)
    w = np.ascontiguousarray(W[:,active])
    ub = np.zeros(len(active),dtype=np.int64)
    for cl in part:
        ub += w[cl[0]] if len(cl)==1 else w[cl].max(axis=0)
    best[active] = np.minimum(best[active],ub)
    active = np.flatnonzero(best>Pvec)
    print("order/classes/unclosed/first upper:",idx,len(part),len(active),int(best[0]),flush=True)
print("remaining first/last:",[jobs[i][:2] for i in active[:10]],
      [jobs[i][:2] for i in active[-10:]],flush=True)

# Pilot an integer multicover. Reuse an unsaturated vertex across cliques;
# each subtraction is backed by an explicit pairwise-conflicting class.
def weighted_cover(order,edges,w):
    residual = [int(w[v]) for v in order]
    avail = sum(1<<j for j,t in enumerate(residual) if t)
    budget = steps = 0
    while avail:
        cand,cl = avail,[]
        while cand:
            bit = cand & -cand
            v = bit.bit_length()-1
            cl.append(v)
            cand &= edges[v]
        delta = min(residual[v] for v in cl)
        budget += delta
        steps += 1
        for v in cl:
            residual[v] -= delta
            if not residual[v]:
                avail ^= 1<<v
    assert not any(residual)
    return budget,steps

pilot = [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4),(5,5),(5,10),(10,10),(10,20),(20,30)]
lookup = {j[:2]:i for i,j in enumerate(jobs)}
for pq in pilot:
    if pq not in lookup:
        continue
    idx = lookup[pq]
    results = []
    for mode in (0,1):
        order = order_for(W[:,idx],mode)
        results.append(weighted_cover(order,reorder(order),W[:,idx]))
    print("pilot (p,q), P, partition upper, [(multicover,steps)]:",
          pq,jobs[idx][2],int(best[idx]),results,flush=True)
print("elapsed seconds:",round(monotonic()-start,2))
```
