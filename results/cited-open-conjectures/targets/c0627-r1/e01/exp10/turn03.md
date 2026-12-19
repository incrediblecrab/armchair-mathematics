```python
import numpy as np
from itertools import combinations_with_replacement, permutations
from math import comb
from time import monotonic

# Exhaust the full-cell supports, not just a sample. A witness under cap 3
# at q=4 scales to a witness under cap 3q/4 for every dyadic q >= 4.
start = monotonic()
pc = np.array([i.bit_count() for i in range(32)], dtype=np.uint8)
P = ((np.arange(1,31)[:,None] >> np.arange(5)) & 1).astype(np.int16)
D = np.array([np.bincount(x, minlength=5)
              for x in combinations_with_replacement(range(5),6)])
s = np.array([-1,1,1,1,-2])
F = np.concatenate([4*D+u*s for u in range(4)])
F = F[(F>=0).all(1)].astype(np.int16)
FS = (F @ P.T).astype(np.uint8)
bits = np.arange(5)
pow6 = 6**bits
degs = (np.arange(6**5)[:,None] // pow6) % 6
card = degs.sum(1)
N = len(F)
rank = np.zeros((len(degs),N), dtype=np.uint16)
num = np.zeros(len(degs), dtype=np.int16)
for k in (11,12,13,14):
    ix = np.flatnonzero(card==k)
    fit = np.ones((len(ix),N), dtype=bool)
    cost = np.zeros((len(ix),N), dtype=np.int32)
    for j in range(5):
        d = degs[ix,j,None].astype(np.int32)
        f = F[None,:,j].astype(np.int32)
        fit &= f <= 3*d
        cost += (k*f-24*d)**2
    cost[~fit] = 10**8
    rank[ix] = np.argsort(cost, axis=1, kind='stable')
    num[ix] = fit.sum(1)

# T[column_support, requested_column_sum, row_subset].
T = np.minimum(3*pc[np.arange(32)[:,None] & np.arange(1,31)][ :,None,:],
               np.arange(25, dtype=np.uint8)[None,:,None])
def fits(cm, ri, ci):
    c = F[ci]
    z = T[cm[:,0], c[:,0]].copy()
    for j in range(1,5):
        z += T[cm[:,j], c[:,j]]
    return (FS[ri] <= z).all(1)

def allpairs(cm, rid, cid):
    R = rank[rid,:num[rid]]
    C = rank[cid,:num[cid]]
    for ci in C:
        rhs = T[cm, F[ci]].sum(axis=0)
        if (FS[R] <= rhs).all(1).any():
            return True
    return False

def decode(m):
    rm = ((m[:,None] >> (5*bits)) & 31).astype(np.uint8)
    cm = np.stack([(((rm >> j) & 1) @ (2**bits)) for j in bits],axis=1)
    return rm, cm.astype(np.uint8)

# Permuting rows 1,2,3 or columns 1,2,3 just permutes coordinates in A.
# The largest integer mask in each orbit has those rows AND columns sorted.
reps = {k: [] for k in (11,12,13,14)}
w15 = np.array([i.bit_count() for i in range(32768)],dtype=np.uint8)
lo = np.arange(32768,dtype=np.int32)
for hi in range(0,1024,8):
    h = np.arange(hi,hi+8,dtype=np.int32)[:,None]
    m = ((h<<15) | lo).ravel()
    w = (w15[h] + w15[lo]).ravel()
    r1,r2,r3 = (m>>5)&31,(m>>10)&31,(m>>15)&31
    ok = (w>=11)&(w<=14)&(r1<=r2)&(r2<=r3)
    m,w = m[ok],w[ok]
    _,cm = decode(m)
    ok = (cm[:,1]<=cm[:,2]) & (cm[:,2]<=cm[:,3])
    for k in reps:
        reps[k].append(m[ok & (w==k)])
reps = {k: np.concatenate(v) for k,v in reps.items()}
print("double-sorted supports:", {k:len(v) for k,v in reps.items()},flush=True)

perm = [(0,*p,4) for p in permutations((1,2,3))]
def orbit_failures(bad):
    if not bad:
        return 0
    m = np.array(bad,dtype=np.int32)
    rm,_ = decode(m)
    flags = np.zeros(1<<25,dtype=bool)
    for p in perm:
        # Relabel columns using a small lookup table, then permute rows.
        tab = sum((((np.arange(32)>>p[j])&1)<<j) for j in bits)
        rel = tab[rm]
        for h in perm:
            flags[rel[:,h] @ (1<<(5*bits))] = True
    return int(flags.sum())

def census(k, budget):
    bad = []
    deep = 0
    V = reps[k]
    for off in range(0,len(V),2048):
        if monotonic()-start > budget:
            print("partial only",k,off,"of",len(V),"bad reps so far",len(bad),flush=True)
            return None
        m = V[off:off+2048]
        rm,cm = decode(m)
        a,b = pc[rm] @ pow6, pc[cm] @ pow6
        live = np.arange(len(m))
        # Prefer margins nearest proportional use of the capacity. No
        # heuristic rejection: everything left goes through ALL margin pairs.
        for t in range(10):
            for i in range(t+1):
                j = t-i
                ix = live[(num[a[live]]>i) & (num[b[live]]>j)]
                if not len(ix):
                    continue
                hit = fits(cm[ix],rank[a[ix],i],rank[b[ix],j])
                keep = np.ones(len(m),dtype=bool)
                keep[ix[hit]] = False
                live = live[keep[live]]
                if not len(live):
                    break
            if not len(live):
                break
        deep += len(live)
        for h in live:
            if not allpairs(cm[h],a[h],b[h]):
                bad.append(int(m[h]))
    count = orbit_failures(bad)
    print("cells, all labeled supports, negative, positive, deep reps, example negatives:",
          k,comb(25,k),count,comb(25,k)-count,deep,bad[:12],flush=True)
    return count

n12 = census(12,245)
if n12 == 0:
    print("by containment all 13- and 14-cell supports are positive",flush=True)
else:
    n13 = census(13,260)
    if n13 == 0:
        print("by containment all 14-cell supports are positive",flush=True)
    else:
        census(14,275)
census(11,280)
```
