```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
import numpy as np
from scipy.optimize import linear_sum_assignment

I = np.arange(25,dtype=np.uint8)
A = np.array([[(x%5+y%5)%5+5*((x//5+y//5)%5) for y in range(25)]
              for x in range(25)],dtype=np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5+
               5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in range(25)]
              for x in range(25)],dtype=np.uint8)
u,v = np.array(list(combinations(range(25),2))).T
N = np.arange(300)
T = np.tile(I,(300,1))
T[N,u],T[N,v] = v,u
d = A[v,np.argmax(A==0,axis=1)[u]]
m = M[3,A[u,v]]
a = np.argmax(M==1,axis=1)[M[d,d]]
H = M[a[:,None],A[I,m[:,None]]]
HI = np.argsort(H,axis=1).astype(np.uint8)
hd = {bytes(h):k for k,h in enumerate(H)}
mul = np.array([[hd[bytes(p)] for p in H[:,h]] for h in H],dtype=np.int16)
div = np.argsort(mul,axis=1).astype(np.int16)
def conj(p):
    return np.take_along_axis(H,p[HI],axis=1)

# Three collinear labels: this orbit failed the full-H equivariance test.
w = I.copy()
w[[0,1,2]] = [1,2,0]
W = conj(w)
assert len(set(map(bytes,W)))==300
P = w[T]
seen = {}
imgs, reps, special = [], [], []
for p in list(T)+list(P):
    b = bytes(p)
    if b in seen:
        continue
    i = len(imgs)
    img = conj(p)
    for g,q in enumerate(img):
        seen[bytes(q)] = (i,g)
    imgs.append(img)
    reps.append(p)
    special.append(np.count_nonzero(p!=I)==2 or np.all(p[5:]==I[5:]))
imgs = np.array(imgs)
reps = np.array(reps)
nc = len(reps)
core = np.flatnonzero(special)
outer = np.flatnonzero(~np.array(special))
assert len(outer)==290 and all(len(set(map(bytes,imgs[i])))==300 for i in outer)
assert all(sum(seen[bytes(p)][0]==i for p in P)==1 for i in outer)
phase = np.full((nc,300),-1,dtype=np.int16)
seed = {bytes(t):k for k,t in enumerate(T)}
rng = np.random.Generator(np.random.PCG64(250304))
BAD = 1<<43

# Solve a whole exceptional double coset as a bipartite matching.
# Multiple offsets may send the same sparse left key to the same right key.
D = dict(seed)
for i in core:
    if bytes(reps[i]) in seed:
        phase[i] = [seed[bytes(p)] for p in imgs[i]]
        continue
    lookup = {}
    gg = []
    lab = []
    for g,p in enumerate(imgs[i]):
        b = bytes(p)
        if b not in lookup:
            lookup[b] = len(gg)
            gg.append(g)
        lab.append(lookup[b])
    gg = np.array(gg)
    lab = np.array(lab)
    ps = imgs[i,gg]
    tgt = lab[mul[gg]]
    n = len(gg)
    prior = np.frombuffer(b''.join(D),dtype=np.uint8).reshape(-1,25)
    pk = np.fromiter(D.values(),dtype=np.int16)
    cost0 = rng.integers(0,1<<27,(n,300),dtype=np.int64)
    for r,p in enumerate(ps):
        cost0[r,pk[np.count_nonzero(prior!=p,axis=1)<=4]] = BAD
    dist = np.count_nonzero(ps[:,None,:]!=ps[None,:,:],axis=2)
    for it in range(1000):
        cost = np.full((n,n),BAD,dtype=np.int64)
        np.minimum.at(cost,(np.arange(n)[:,None],tgt),cost0)
        rr,cc = linear_sum_assignment(cost)
        assert np.all(cost[rr,cc]<BAD)
        ks = np.argmax((tgt==cc[:,None]) & (cost0==cost[rr,cc,None]),axis=1)
        x,y = np.nonzero(np.triu((dist<=4)&(ks[:,None]==ks),1))
        if not len(x):
            break
        cost0[y,ks[y]] = BAD
    else:
        raise RuntimeError("exceptional matching iteration limit")
    phase[i] = ks[lab]
    for p,k in zip(ps,ks):
        D[bytes(p)] = int(k)
print("exceptional/ordinary double cosets, certified core centers:",
      len(core),len(outer),len(D),flush=True)

# For an ordinary orbit i, its one slot in row w^g is p_i^g. Selecting
# offset k consumes symbol j=g h_k. Distinct symbols in every column
# are exactly the opposite-coset condition. Distinct symbols in every
# row are exactly the coverage condition. Check regularity after the core.
avail = np.ones((300,300),dtype=bool)  # indexed by g,j, not g,k
for g,row in enumerate(W):
    ks = [D[bytes(p)] for p in row[T] if bytes(p) in D]
    assert len(ks)==len(set(ks))==10
    avail[g,mul[g,ks]] = False
assert np.all(avail.sum(axis=0)==290) and np.all(avail.sum(axis=1)==290)
print("residual bipartite degrees on both sides: 290",flush=True)

# Add a full ordinary double coset per step. First enforce every packing
# constraint as well as row and opposite-coset constraints. On a greedy
# stall, retain the exact pack prefix and additionally test how far a
# regular-graph factorization ALONE falls short of a true extension.
prefix = []
stall = None
cutcount = 0
for step,i in enumerate(outer):
    allowed = avail[N[:,None],mul].copy()
    if stall is None:
        js,hs = np.nonzero((np.count_nonzero(imgs!=reps[i],axis=2)<=4)
                            & (phase>=0))
        for lo in range(0,len(js),1024):
            jj,hh = js[lo:lo+1024],hs[lo:lo+1024]
            ks = phase[jj[:,None],mul[hh]]
            allowed[N[None,:],ks] = False
        hs = np.flatnonzero((np.count_nonzero(imgs[i]!=reps[i],axis=1)<=4)
                            & np.any(imgs[i]!=reps[i],axis=1))
    cost = rng.integers(0,1<<26,(300,300),dtype=np.int64)
    cost[~np.take_along_axis(allowed,div,axis=1)] = BAD
    for it in range(150):
        rr,cc = linear_sum_assignment(cost)
        if np.any(cost[rr,cc]==BAD):
            break
        ks = div[N,cc]
        if stall is not None or not len(hs):
            break
        x,y = np.nonzero(ks[None,:]==ks[mul[hs]])
        if not len(x):
            break
        cuts = np.unique(np.maximum(y,mul[hs[x],y]))
        cost[cuts,cc[cuts]] = BAD
        cutcount += len(cuts)
    else:
        cc = None
    if cc is None or np.any(cost[N,cc]==BAD):
        assert stall is None
        stall = step
        print("first packing-aware greedy stall; regular residual degree:",
              step,300-10-step,flush=True)
        cost = rng.integers(0,1<<26,(300,300),dtype=np.int64)
        cost[~avail] = BAD
        rr,cc = linear_sum_assignment(cost)
        assert np.all(cost[rr,cc]<BAD)
        ks = div[N,cc]
    if stall is None:
        prefix.append(i)
    phase[i] = ks
    avail[N,cc] = False
assert not avail.any()
packorbit = set(core)|set(prefix)
D = {b:int(phase[i,g]) for b,(i,g) in seen.items()}
right = set()
groups = [[] for _ in N]
pack = [[] for _ in N]
for b,(i,g) in seen.items():
    k = D[b]
    assert 0<=k<300
    right.add(bytes(imgs[i,mul[g,k]]))
    groups[k].append(b)
    if i in packorbit:
        pack[k].append(b)
assert right==set(D)
for row in W:
    assert {D[bytes(p)] for p in row[T]}==set(range(300))
maxsupp = uniq = pairs_total = prefix_unique = 0
rows = set(map(bytes,W))|{bytes(I)}
for k in N:
    ps = np.frombuffer(b''.join(groups[k]),dtype=np.uint8).reshape(-1,25)
    prod = ps[:,T].reshape(-1,25)
    maxsupp = max(maxsupp,int(np.count_nonzero(prod!=I,axis=1).max()))
    ss = set(map(bytes,prod))
    assert rows<=ss
    uniq += len(ss)
    pairs_total += len(prod)
    qs = np.frombuffer(b''.join(pack[k]),dtype=np.uint8).reshape(-1,25)
    zz = set(map(bytes,qs[:,T].reshape(-1,25)))
    assert len(zz)==300*len(qs)
    prefix_unique += len(zz)
minmove = min(np.count_nonzero(h!=I) for h in H if np.any(h!=I))
assert 2*maxsupp<minmove
print("packing prefix: whole double cosets, centers, distinct products, matching cuts:",
      len(packorbit),prefix_unique//300,prefix_unique,cutcount)
print("completed transversal: whole double cosets, centers, exact covered rows in each orientation:",
      nc,len(D),len(rows))
print("products with multiplicity / distinct / excess / max sparse support:",
      pairs_total,uniq,pairs_total-uniq,maxsupp)
print("phase sha256:",sha256(b''.join(b+D[b].to_bytes(2,'little') for b in sorted(D))).hexdigest())
```
