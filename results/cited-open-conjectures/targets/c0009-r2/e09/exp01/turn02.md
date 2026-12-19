```python
import numpy as np
from itertools import combinations
from time import monotonic

t0 = monotonic()
red = np.array([[(x-y) % 8 not in (1, 4, 7) for y in range(8)]
                for x in range(8)])
step = 5**np.arange(8)
N = 5**8
ids = np.arange(N)
cnt = ((ids[:, None] // step) % 5).astype(np.int16)
size = cnt.sum(axis=1)
layers = [ids[size == k] for k in range(33)]

# F[m,x]: guaranteed inward rank anchored at x, with multiset m on one side.
# Inspect the farthest vertex y: skip it, or use xy and switch orientation.
# H[m,x]: maximum possible rank, bounded by an ordinary red path from x.
F = np.ones((N,8), dtype=np.int16)
H = np.ones_like(F)
# Q[m]: lower bound on the sum of (right-facing rank - 1) inside m.
Q = np.zeros(N, dtype=np.int16)
for k in range(1,33):
    I = layers[k]
    F[I] = 100
    Q[I] = 1000
    for y in range(8):
        J = I[cnt[I,y] > 0]
        P = J-step[y]
        ext = (1+F[P,y,None])*red[y]
        F[J] = np.minimum(F[J], np.maximum(F[P], ext))
        H[J] = np.maximum(H[J], (1+H[P,y,None])*red[y])
        Q[J] = np.minimum(Q[J], Q[P]+F[P,y]-1)

edges = ((cnt @ red.astype(np.int16))*cnt).sum(axis=1)//2
# Subtract self-loops before dividing by two (important for odd sizes).
edges = (((cnt @ red.astype(np.int16))*cnt).sum(axis=1)-size)//2
capacity = np.array([sum(min(j,12) for j in range(k)) for k in range(33)])
# By telescoping on this prefix, its boundary deficits plus internal
# red-cell excess equal capacity[k] + sum(right ranks - 1) - 2*edges.
lb = np.maximum(0,capacity[size]+Q-2*edges)
ok = lb+lb[::-1] <= 4

# Every complete red 7-by-7 rectangle across a cut forces an alternating 14.
bic = set()
for mask in range(1,256):
    A = [x for x in range(8) if mask>>x&1]
    B = tuple(np.nonzero(red[A].all(axis=0))[0])
    if not B: continue
    A = tuple(np.nonzero(red[list(B)].all(axis=0))[0])
    bic.add((A,B))
for a,b in bic:
    ok &= ~((cnt[:,a].sum(axis=1)>=7) & ((4-cnt[:,b]).sum(axis=1)>=7))

# Enforce necessary projections on each diamond, including order of
# transitions through its count lattice, not just admissible cut vectors.
AA = list(combinations(range(16),4))
BB = np.array(list(combinations(range(12),4)))
surv = []
for k in range(0,len(AA),32):
    A = AA[k:k+32]
    rest = np.array([[p for p in range(16) if p not in a] for a in A])
    W = np.zeros((len(A),len(BB),16),dtype=np.uint8)
    np.put_along_axis(W,np.broadcast_to(np.array(A)[:,None,:],(len(A),len(BB),4)),1,axis=2)
    np.put_along_axis(W,rest[:,BB],2,axis=2)
    W = W.reshape(-1,16)
    L = np.ones_like(W)
    R = np.ones_like(W)
    keep = np.ones(len(W),dtype=bool)
    for d in range(1,16):
        e = W[:,:-d]+W[:,d:] != 3
        a,b = L[:,1:],R[:,:-1]
        L,R = np.maximum(a,(1+b)*e),np.maximum(b,(1+a)*e)
        keep &= (L.max(axis=1)<=13) & (R.max(axis=1)<=13)
    surv.append(W[keep])
S = np.concatenate(surv)
inc = np.array([1,9,45])
prefix = np.zeros(S.shape,dtype=np.int16)
prefix[:,1:] = np.cumsum(inc[S[:,:-1]],axis=1)
signature = 3*prefix+S
diamonds = []
for d in combinations(range(8),4):
    misses = [(x,y) for x,y in combinations(d,2) if not red[x,y]]
    if len(misses)!=1: continue
    a,b = misses[0]
    c,e = sorted(set(d)-{a,b})
    diamonds.append((a,b,c,e))

# Edge costs enforce the boundary deficit forced by each endpoint's
# maximum ordinary path in its prefix/suffix. F excludes forced rank 14.
okedge = np.zeros((N,8),dtype=bool)
cost = np.zeros((N,8),dtype=np.int16)
for x in range(8):
    I = ids[cnt[:,x]<4]
    P = N-1-(I+step[x])
    okedge[I,x] = (ok[I] & ok[I+step[x]] & (F[I,x]<=13) & (F[P,x]<=13))
    cost[I,x] = (np.maximum(0,np.minimum(13,size[I]+1)-H[I,x])
                 +np.maximum(0,np.minimum(13,size[P]+1)-H[P,x]))
# Normalize the first label, but do not assume any other symmetry.
okedge[0,1:] = False
print("diamond words",len(S),"bicliques",len(bic),"cuts after initial filters",
      int(ok.sum()),"F at full-minus-anchor",F[N-1-step[0],0],flush=True)

projections = []
for a,b,c,e in diamonds:
    ix = (cnt[:,c]+cnt[:,e]+9*cnt[:,a]+45*cnt[:,b]).astype(np.int16)
    projections.append((ix,[(a,1),(b,2),(c,0),(e,0)]))
alive = [np.ones(len(S),dtype=bool) for _ in diamonds]
for rnd in range(100):
    prev = int(okedge.sum())
    for k,(ix,letters) in enumerate(projections):
        avail = np.zeros(675,dtype=bool)
        for x,v in letters:
            avail[3*ix[okedge[:,x]]+v] = True
        alive[k] &= avail[signature].all(axis=1)
        support = np.zeros(675,dtype=bool)
        support[signature[alive[k]]] = True
        for x,v in letters:
            okedge[:,x] &= support[3*ix+v]

    f = np.full(N,1000,dtype=np.int16)
    g = np.full(N,1000,dtype=np.int16)
    f[0] = g[-1] = 0
    for k in range(32):
        for x in range(8):
            I = layers[k]
            I = I[okedge[I,x]]
            f[I+step[x]] = np.minimum(f[I+step[x]],f[I]+cost[I,x])
    for k in range(31,-1,-1):
        for x in range(8):
            I = layers[k]
            I = I[okedge[I,x]]
            g[I] = np.minimum(g[I],g[I+step[x]]+cost[I,x])
    for x in range(8):
        I = ids[okedge[:,x]]
        okedge[I,x] &= f[I]+cost[I,x]+g[I+step[x]]<=4
    cur = int(okedge.sum())
    print("round",rnd,"live transitions",cur,"minimum relaxed cost",int(f[-1]),
          "diamond domains",[int(z.sum()) for z in alive],flush=True)
    if not cur:
        print("UNSAT: no word in the family")
        break
    if cur==prev:
        print("Relaxation survives. Live midcuts:",
              sum(bool(okedge[i].any()) for i in layers[16]))
        print("live cuts by depth", [int(okedge[I].any(axis=1).sum()) for I in layers])
        break
print("seconds",round(monotonic()-t0,2))
```
