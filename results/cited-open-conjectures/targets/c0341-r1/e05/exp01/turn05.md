```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache
import numpy as np

start = time.monotonic()
F = (0, 1, 2)
faces = [(0, 1, 5), (0, 4, 5), (3, 4, 5)]
def seam(f):
    return [tuple(sorted(e)) for e in it.combinations(f, 2)]
T = seam(F)
P = [e for e in it.combinations(range(6), 2) if e[0] % 3 != e[1] % 3 and e not in T]
E = T + P
print("center edge order", E, "private cap edge order", P, flush=True)

# Strengthen each core edge, keeping its original path, by adding two
# private parallel paths of lengths e and 9-e, e in {2,4,6,8}.
# If the current parity distances are de,do, choose 9-do <= e <= de.
# Such an even e in [2,8] exists since de+do >= 9 and endpoints differ.
# Adding either path creates no short odd cycle, nor does adding both:
# a simple cycle using both is their length-9 union. Thus saturation can
# be performed successively on the FULL glued graph, including both caps.
# Its constraints imply the original ones since e<=de and 9-e<=do.
even = np.array([2,4,6,8], dtype=np.int16)
odd = 9-even
allow = [(2,3), (1,2), (0,1), (0,)]
def transform(a):
    for k in range(a.ndim):
        x = np.moveaxis(a, k, 0)
        a = np.moveaxis(np.stack((x[2]|x[3], x[1]|x[2], x[0]|x[1], x[0])), 0, k)
    return a
def index(d):
    z = 0
    for v in d:
        z = 4*z + int(v)
    return z
def digits(x, n):
    return tuple((x >> (2*i)) & 3 for i in reversed(range(n)))
def bitids(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
def packed(a):
    return int.from_bytes(np.packbits(a.ravel(),bitorder="little").tobytes(),"little")

# Exact shortest paths in every private cap's weighted parity double cover.
N = 4**9
private_good = np.zeros(N,dtype=bool)
boundary_d = np.zeros((N,3,2),dtype=np.int16)
for lo in range(0,N,2048):
    zz = np.arange(lo, min(lo+2048,N))
    d = np.full((len(zz),12,12),90,dtype=np.int16)
    d[:,np.arange(12),np.arange(12)] = 0
    for k,(i,j) in enumerate(P):
        q = (zz >> (2*(8-k))) & 3
        for b in range(2):
            for c,w in ((b,even[q]),(1-b,odd[q])):
                d[:,2*i+b,2*j+c] = d[:,2*j+c,2*i+b] = w
    for v in range(12):
        np.minimum(d,d[:,:,v,None]+d[:,None,v,:],out=d)
    private_good[zz] = (d[:,np.arange(0,12,2),np.arange(1,12,2)]>=9).all(axis=1)
    for k,(i,j) in enumerate(T):
        boundary_d[zz,k,:] = d[:,2*i,2*j:2*j+2]

colors = [i for i in range(128) if i.bit_count()==3]
pc = np.array([i.bit_count() for i in range(128)],dtype=np.uint8)
def key(x,y,z):
    return ((pc[x&y].astype(np.int32)*4+pc[x&z])*4+pc[y&z])*4+pc[x&y&z]
rep = {}
for b,c in it.product(colors,repeat=2):
    rep.setdefault(int(key(7,b,c)), (7,b,c))
corners = [rep[z] for z in sorted(rep)]
assert len(corners)==35
orb = np.full(256,255,dtype=np.uint8)
for r,A in enumerate(corners):
    orb[key(*A)] = r
Q = list(np.array(list(it.product(colors,repeat=3)),dtype=np.uint8).T)
S = np.zeros(N,dtype=np.uint64)
# Center coloring codes on the edges NOT in the two marked facial boundaries.
# A pair of triple orbits already specifies every overlap on the boundaries.
fixed = [T+[e for e in seam(f) if e not in T] for f in faces]
free = [[e for e in E if e not in fixed[h]] for h in range(3)]
groups = [{} for _ in faces]
for r,A in enumerate(corners):
    V = list(A)+Q
    t = {e:pc[V[e[0]]&V[e[1]]] for e in E}
    def overlaps(es):
        z = np.zeros(len(Q[0]),dtype=np.int32)
        for e in es:
            z = 4*z+t[e]
        return z
    S[overlaps(P)] |= np.uint64(1<<r)
    for h,f in enumerate(faces):
        sr = orb[key(*(V[i] for i in f))]
        z = overlaps(free[h])
        for s in np.unique(sr):
            a = np.zeros(4**len(free[h]),dtype=bool)
            a[z[sr==s]] = True
            groups[h][r,int(s)] = packed(transform(a.reshape((4,)*len(free[h]))))
S = transform(S.reshape((4,)*9)).ravel()

# A cap excursion with distinct boundary ends can be replaced by a
# saturated seam path of the same parity and no greater length precisely
# when its private parity distances are >= the seam lengths. Consequently
# the following local tests are also sufficient for GLOBAL odd girth:
# excursions based at a single corner cannot themselves be short and odd.
good = np.zeros((64,N),dtype=bool)
robust, minimal, witnesses = {}, {}, {}
for a in it.product(range(4),repeat=3):
    i = index(a)
    ev,od = even[list(a)],odd[list(a)]
    if any(sum((od if b else ev)[k] for k,b in enumerate(bs))<9
           for bs in it.product(range(2),repeat=3) if sum(bs)%2):
        continue
    g = private_good & (boundary_d[:,:,0]>=ev).all(axis=1) & (boundary_d[:,:,1]>=od).all(axis=1)
    good[i] = g
    seam_mask = sum(1<<r for r,A in enumerate(corners) if all(
        (A[u]&A[v]).bit_count() in allow[d] for (u,v),d in zip(T,a)))
    ids = np.flatnonzero(g)
    if not len(ids):
        continue
    m,first = np.unique(S[ids] & np.uint64(seam_mask),return_index=True)
    masks = list(map(int,m))
    robust[i] = int(np.bitwise_and.reduce(m))
    minimal[i] = [x for x in masks if not any(x!=y and x&y==y for y in masks)]
    witnesses[i] = dict(zip(masks, map(int,ids[first])))
good_n = good.sum(axis=1).tolist()
print("eligible saturated private caps",int(private_good.sum()),"of",N,
      "eligible saturated single octahedra",sum(good_n),"of",4**12,flush=True)
print("eligible ordered seam signatures",len(robust),
      "robust orbit count histogram",sorted(Counter(m.bit_count() for m in robust.values()).items()),
      "minimal masks per signature",sorted(Counter(map(len,minimal.values())).items()),flush=True)
print("setup seconds",round(time.monotonic()-start,1),flush=True)

for h,f in enumerate(faces):
    axes = [E.index(e) for e in fixed[h]+free[h]]
    grid = good.reshape((4,)*12).transpose(axes).reshape(4**len(fixed[h]),-1)
    @lru_cache(None)
    def covers(a,b):
        z = 0
        for r in bitids(a):
            for s in bitids(b):
                z |= groups[h].get((r,s),0)
        return z
    counts = Counter()
    example = None
    for pos,row in enumerate(grid):
        alive = packed(row)
        if not alive:
            continue
        fixedvals = dict(zip(fixed[h],digits(pos,len(fixed[h]))))
        a,b = (index(fixedvals[e] for e in seam(face)) for face in (F,f))
        n = alive.bit_count()
        counts["eligible centers"] += n
        counts["eligible labeled saturated gluings"] += n*good_n[a]*good_n[b]
        miss = alive & ~covers(robust[a],robust[b])
        counts["centers failing universal-triple shortcut"] += miss.bit_count()
        if not miss:
            continue
        any_miss = 0
        for ma,mb in it.product(minimal[a],minimal[b]):
            bad = miss & ~covers(ma,mb)
            if bad:
                any_miss |= bad
                if example is None:
                    j = (bad&-bad).bit_length()-1
                    ds = {**fixedvals,**dict(zip(free[h],digits(j,len(free[h]))))}
                    example = (tuple(ds[e] for e in E),digits(witnesses[a][ma],9),
                               digits(witnesses[b][mb],9),hex(ma),hex(mb))
        counts["centers with some incompatible cap pair"] += any_miss.bit_count()
    assert counts["eligible centers"]==sum(good_n)
    print("second face",f,"counts",dict(counts),
          "first incompatible (digits e=2+2*d, odd=9-e)",example,
          "seconds",round(time.monotonic()-start,1),flush=True)
```
