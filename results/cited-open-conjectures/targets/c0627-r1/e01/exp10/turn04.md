```python
import numpy as np
from itertools import combinations_with_replacement
from math import comb
from time import monotonic

# Test arbitrary, nonuniform caps on 13 occupied cells, the smallest
# possible support for q>=8. Try to certify all exponents at once.
# Look for a single pair of quarter-q margins that works regardless of
# which one of the 13 cells is erased in an auxiliary unit-capacity graph.
# A cut containing t occupied cells then demands at most max(0,t-1)*q.
# The real cut has capacity >= 12q-6-(13-t)(q-1)=(t-1)q+7-t.
# For 1<=t<=7 this suffices directly; for t>=7 it is >=6q.
# Consequently this test covers EVERY placement of the 12q-6 copies on
# that support, not just matrices that have many entries >=3q/4.
start = monotonic()
bits = np.arange(5)
subs = np.arange(1,31)
P = ((subs[:,None] >> bits) & 1).astype(np.int16)
pc = np.array([i.bit_count() for i in range(32)], dtype=np.int16)
D = np.array([np.bincount(x,minlength=5)
              for x in combinations_with_replacement(range(5),6)])
F = np.concatenate([4*D + u*np.array([-1,1,1,1,-2]) for u in range(4)])
F = F[(F>=0).all(1)].astype(np.int16)
FS = (F @ P.T).astype(np.uint8)
pow6 = 6**bits
degs = (np.arange(6**5)[:,None] // pow6) % 6
rank = np.zeros((len(degs),len(F)),dtype=np.uint16)
num = np.zeros(len(degs),dtype=np.int16)
ix = np.flatnonzero(degs.sum(1)==13)
cap = 4*np.maximum(0,degs[ix]-1)
cost = np.zeros((len(ix),len(F)),dtype=np.int32)
ok = np.ones_like(cost,dtype=bool)
for j in bits:
    x = F[None,:,j].astype(np.int32)
    y = cap[:,j,None].astype(np.int32)
    ok &= x<=y
    cost += (x*cap.sum(1)[:,None]-24*y)**2
cost[~ok] = 10**8
rank[ix] = np.argsort(cost,axis=1,kind="stable")
num[ix] = ok.sum(1)

n_in = pc[np.arange(32)[:,None] & subs]
cgrid = np.arange(25)[None,:,None]
T = np.minimum(4*n_in[:,None,:], cgrid).astype(np.uint8)
loss = T-np.minimum(4*np.maximum(n_in[:,None,:]-1,0),cgrid).astype(np.uint8)
def rhs(cm, cids):
    c = F[cids]
    z = T[cm[:,0],c[:,0]].copy()
    lost = loss[cm[:,0],c[:,0]].copy()
    for j in range(1,5):
        z += T[cm[:,j],c[:,j]]
        np.maximum(lost,loss[cm[:,j],c[:,j]],out=lost)
    return z-lost

def decode(m):
    rm = ((m[:,None] >> (5*bits)) & 31).astype(np.uint8)
    cm = np.stack([((rm >> j) & 1) @ (2**bits) for j in bits],axis=1)
    return rm,cm.astype(np.uint8)

# Every row/column S3 x S3 orbit has a simultaneously sorted member.
# Later require exact orbit multiplicities, not a division by 36.
from itertools import permutations
perms = [(0,*p,4) for p in permutations((1,2,3))]
tab = np.array([sum((((np.arange(32)>>p[j])&1)<<j) for j in bits)
                for p in perms])
def orbit_union(m):
    flags = np.zeros(1<<25,dtype=bool)
    for off in range(0,len(m),4096):
        rm,_ = decode(np.asarray(m[off:off+4096],dtype=np.int32))
        for t in tab:
            r = t[rm]
            for p in perms:
                flags[r[:,p] @ (1<<(5*bits))] = True
    return int(flags.sum())

w = np.array([i.bit_count() for i in range(32768)],dtype=np.uint8)
lo = np.arange(32768,dtype=np.int32)
vv = []
for hi in range(0,1024,8):
    h = np.arange(hi,hi+8,dtype=np.int32)[:,None]
    m = ((h<<15)|lo)[w[h]+w==13]
    a,b,c = (m>>5)&31,(m>>10)&31,(m>>15)&31
    m = m[(a<=b)&(b<=c)]
    _,cm = decode(m)
    vv.append(m[(cm[:,1]<=cm[:,2])&(cm[:,2]<=cm[:,3])])
V = np.concatenate(vv)
rng = np.random.default_rng(4132026)
rng.shuffle(V)
failed = []
done = deep = 0
for off in range(0,len(V),2048):
    if monotonic()-start > 175:
        break
    m = V[off:off+2048]
    rm,cm = decode(m)
    a,b = pc[rm] @ pow6, pc[cm] @ pow6
    live = np.arange(len(m))
    for k in range(7):
        for i in range(k+1):
            j = k-i
            h = live[(num[a[live]]>i)&(num[b[live]]>j)]
            if not len(h):
                continue
            fits = (FS[rank[a[h],i]]<=rhs(cm[h],rank[b[h],j])).all(1)
            keep = np.ones(len(m),dtype=bool)
            keep[h[fits]] = False
            live = live[keep[live]]
        if not len(live):
            break
    deep += len(live)
    for h in live:
        rr = rank[a[h],:num[a[h]]]
        cc = rank[b[h],:num[b[h]]]
        zz = rhs(np.broadcast_to(cm[h],(len(cc),5)),cc)
        if not len(rr) or not len(cc) or not (FS[rr,None,:]<=zz).all(2).any():
            failed.append(int(m[h]))
    done += len(m)
print("single-erasure test: sorted supports processed/total, deep, failed:",
      done,len(V),deep,len(failed),flush=True)
if done==len(V):
    f = orbit_union(failed)
    print("labeled 13-cell supports: certified for all cap placements and q, unresolved:",
          comb(25,13)-f,f,flush=True)
print("sample unresolved support masks:",failed[:20],flush=True)

# On unresolved supports try ALL possible coarse lower-cap patterns, not
# random placements. If h_i=floor(4*M_i/q), then
# (3-h_i)*q/4 <= q-1-M_i. Summing gives sum(3-h_i)<=3 since the
# total full-cell deficit on 13 cells is q-7. Hence it suffices to
# subtract exactly three units from 13 threes. A single cell losing all
# three leaves 12 full cells and was already settled in turn 3.
from itertools import combinations
patterns = []
for i in range(13):
    for j in range(13):
        if i!=j:
            patterns.append((i,i,j))
patterns += list(combinations(range(13),3))
pat = np.array(patterns)
Q = len(pat)
jj = np.arange(Q)
checked = nonpositive = 0
examples = []
pairtests = 0
for mask in failed:
    if monotonic()-start > 255:
        break
    cells = np.array([i for i in range(25) if mask>>i&1])
    mats = np.zeros((Q,25),dtype=np.int16)
    mats[:,cells] = 3
    for j in range(3):
        mats[jj,cells[pat[:,j]]] -= 1
    mats = mats.reshape(Q,5,5)
    rs,cs = mats.sum(2),mats.sum(1)
    # Rank candidate margins for each distinct capacity profile.
    def ranked(S):
        uniq,idx = np.unique(S,axis=0,return_inverse=True)
        a = F[None,:,:].astype(np.int32)
        b = uniq[:,None,:].astype(np.int32)
        fit = (a<=b).all(2)
        cost = ((3*a-2*b)**2).sum(2)
        cost[~fit] = 10**7
        return np.argsort(cost,axis=1,kind="stable")[idx],fit.sum(1)[idx]
    ro,rn = ranked(rs)
    co,cn = ranked(cs)
    table = P @ mats
    live = jj.copy()
    for k in range(6):
        for i in range(k+1):
            j = k-i
            h = live[(rn[live]>i)&(cn[live]>j)]
            if not len(h):
                continue
            z = np.minimum(table[h],F[co[h,j],None,:]).sum(2)
            fits = (FS[ro[h,i]]<=z).all(1)
            keep = np.ones(Q,dtype=bool)
            keep[h[fits]] = False
            live = live[keep[live]]
            pairtests += len(h)
        if not len(live):
            break
    for h in live:
        R,C = ro[h,:rn[h]],co[h,:cn[h]]
        z = np.minimum(table[h],F[C,None,:]).sum(2)
        if not (FS[R,None,:]<=z).all(2).any():
            nonpositive += 1
            if len(examples)<10:
                examples.append((mask,cells[pat[h]].tolist()))
    checked += 1
print("unresolved sorted supports tested at all 442 mixed patterns:",checked,
      "patterns tested:",checked*Q,"coarse negatives:",nonpositive,
      "examples (mask, decremented cell indices):",examples,flush=True)
```
