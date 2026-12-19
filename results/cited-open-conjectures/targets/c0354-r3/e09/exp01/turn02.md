```python
import json, pickle, tempfile, time
from pathlib import Path
from collections import Counter
from math import comb
import numpy as np

start = time.monotonic()
jobs = json.loads(Path("/tmp/iu-h11-p23it3v9.json").read_text())
work = Path(tempfile.mkdtemp(prefix="iu11-cover-"))
H = 11
types = [(a,j-a) for j in range(5) for a in range(j+1)]
word = np.arange(2048,dtype=np.int16)
pc = np.array([int(u).bit_count() for u in word],dtype=np.int8)
height = np.zeros((2048,2048),dtype=np.int8)
for h in range(1,12):
    pref = pc[word & ((1<<h)-1)]
    np.maximum(height,pref[:,None]+pref[None,:]-h,out=height)
profiles = [(a,int(u),b,t) for t,(a,b) in enumerate(types) for u in word
            if height[u,u]>=max(2*a,2*(int(pc[u])+b)-H)]
aa,uu,bb,tt = np.array(profiles,dtype=np.int16).T
right = pc[uu]+bb
def conflicts(v,idx):
    return height[uu[v],uu[idx]] < np.maximum(aa[v]+aa[idx],right[v]+right[idx]-H)
def packed(bits):
    return np.packbits(bits,bitorder="little").tobytes()

groups = {}
allidx = np.arange(len(profiles))
for v in allidx:
    row = conflicts(v,allidx)
    assert not row[v]
    groups.setdefault(packed(row),[]).append(int(v))
members = list(groups.values())
rep = np.array([g[0] for g in members])
Q = len(rep)
adj = [int.from_bytes(packed(conflicts(v,rep)),"little") for v in rep]
mult = np.array([np.bincount(tt[g],minlength=len(types)) for g in members],dtype=np.int64)
print("workspace:",work)
print("profiles, quotient, max twin size, mixed-type twin groups:",len(profiles),Q,
      max(map(len,members)),sum((mult>0).sum(axis=1)>1))
print("quotient conflict degrees min/median/max:",np.percentile([x.bit_count() for x in adj],[0,50,100]))
with (work/"graph.pkl").open("wb") as f:
    pickle.dump((types,profiles,members,adj,mult),f)
(work/"jobs.json").write_text(json.dumps(jobs,separators=(",",":")))

# Cheap simultaneous upper bound: color the compatibility graph once, by
# packing pairwise conflicting vertices into disjoint classes. Each class
# contributes at most its maximum vertex weight in each parameter case.
pqs = [(p,q) for p,q,*_ in jobs]
P = np.array([j[3] for j in jobs],dtype=np.int64)
W = np.array([[comb(p,a)*comb(q,b) for a,b in types] for p,q in pqs],dtype=np.int64) @ mult.T
assert np.max(W.sum(axis=1)) < 2**62
full = (1<<Q)-1
deg = [x.bit_count() for x in adj]
def relabel(order):
    idx = np.array(order)
    out = []
    for v in idx:
        bits = np.unpackbits(np.frombuffer(adj[v].to_bytes((Q+7)//8,"little"),dtype=np.uint8),
                             bitorder="little")
        out.append(int.from_bytes(packed(bits[idx]),"little"))
    return out
def classes(order):
    E = relabel(order)
    avail = full
    while avail:
        part = []
        cand = avail
        while cand:
            bit = cand & -cand
            v = bit.bit_length()-1
            part.append(order[v])
            avail ^= bit
            cand &= E[v] & avail
        yield part

best = W.sum(axis=1)
active = np.arange(len(jobs))
rng = np.random.default_rng(411)
tests = [(2,2),(4,8),(10,10),(10,25),(3,20),(25,40)]
orders = [sorted(range(Q),key=deg.__getitem__),
          sorted(range(Q),key=deg.__getitem__,reverse=True)]
for p,q in tests:
    wt = mult @ [comb(p,a)*comb(q,b) for a,b in types]
    orders += [sorted(range(Q),key=lambda v:(-wt[v],deg[v])),
               sorted(range(Q),key=lambda v:(deg[v]/max(int(wt[v]),1),v))]
for idx,order in enumerate(orders):
    if not len(active):
        break
    part = list(classes(order))
    for cl in part:
        mask = sum(1<<int(v) for v in cl)
        assert all(((mask ^ (1<<int(v))) & ~adj[v])==0 for v in cl)
    w = W[active].T.copy(order="C")
    ub = np.zeros(len(active),dtype=np.int64)
    for cl in part:
        if len(cl)==1:
            ub += w[cl[0]]
        else:
            ub += np.maximum.reduce(w[cl],axis=0)
    best[active] = np.minimum(best[active],ub)
    active = np.flatnonzero(best>P)
    print("order",idx,"classes",len(part),"unclosed",len(active),"first bound",int(best[0]),flush=True)
np.save(work/"partition_bounds.npy",best)
print("remaining first/last:",[pqs[i] for i in active[:8]],[pqs[i] for i in active[-8:]])
print("seconds:",round(time.monotonic()-start,2))
```
