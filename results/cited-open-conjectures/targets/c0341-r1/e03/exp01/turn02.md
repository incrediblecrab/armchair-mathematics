```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

# Exhaust the same two-cap hypothesis at k=3. Category 6 means any length >=6:
# both endpoint parities then allow all intersections, and a core cycle using
# such a path has length >=8, hence cannot have odd length below 9.
k, q = 3, 7
B = [(0,1),(0,2),(1,2)]
F = [(u,v) for u in range(3) for v in range(3,6) if v != u+3] + list(combinations(range(3,6),2))
ei = {e:i for i,e in enumerate(F)}
C = [sum(1<<j for j in c) for c in combinations(range(q),k)]
T = np.array([[(a&b).bit_count() for b in C] for a in C], dtype=np.int32)
def pattern(t):
    return tuple(sorted(sum(((C[x]>>c)&1)<<i for i,x in enumerate(t)) for c in range(q)))
reps = {}
for t in product(range(len(C)),repeat=3):
    reps.setdefault(pattern(t),t)
R = list(reps.values())
assert len(R)+12 <= 64
def possible(h,t):
    return 2*(k-t)<=h if h%2==0 else 2*t+1<=h

# A bit is an exact rational feasible point for all eight seam masses,
# with denominator seven. Compute the set of such bits for every cap.
inner = np.indices((len(C),)*3,dtype=np.int32).reshape(3,-1)
base = np.zeros(4**9,dtype=np.uint64)
for j,t in enumerate(R):
    a = tuple(t)+tuple(inner)
    z = np.zeros(inner.shape[1],dtype=np.int32)
    for u,v in F:
        z = 4*z + T[a[u],a[v]]
    base[np.unique(z)] |= np.uint64(1<<j)
def grow(x,axis):
    slices = list(np.moveaxis(x,axis,0))
    def entry(h):
        r = [s for t,s in enumerate(slices) if possible(h,t)]
        y = r[0]
        for s in r[1:]:
            y = y | s
        return y
    return np.stack([entry(h) for h in range(1,7)],axis=axis)
base = grow(grow(base.reshape((4,)*9),0),1)

def edgeids(w):
    e = [tuple(sorted(i)) for i in zip(w,w[1:])]
    return tuple(ei[i] for i in e) if all(i in ei for i in e) else None
# Cycles with at most one seam vertex stay on a single side. Every other
# short odd cycle is detected by concatenating two or three terminal paths.
local = []
for r in (3,4):
    for p in permutations(range(6),r):
        if p[0]==min(p) and p[1]<p[-1] and sum(x<3 for x in p)<=1:
            ix = edgeids(p+(p[0],))
            if ix is not None:
                local.append(ix)
paths = [[ix for r in (1,2,3) for p in permutations(range(3,6),r)
          if (ix:=edgeids((u,)+p+(v,))) is not None] for u,v in B]

shape = (6,)*7
grids = list(np.ogrid[tuple(slice(1,7) for _ in range(7))])
grids = [a.astype(np.uint8) for a in grids]
hist, example = Counter(), {}
for h0,h1 in product(range(1,7),repeat=2):
    tab = base[h0-1,h1-1]
    for axis in range(7):
        tab = grow(tab,axis)
    L = [h0,h1]+grids
    good = np.ones(shape,dtype=bool)
    for es in local:
        d = sum(L[e] for e in es)
        good &= ~np.asarray(((d%2==1)&(d<9)),dtype=bool)
    sig = np.zeros(shape,dtype=np.uint16)
    for j,pp in enumerate(paths):
        even = np.full(shape,8,dtype=np.uint8)
        odd = np.full(shape,7,dtype=np.uint8)
        for es in pp:
            d = sum(L[e] for e in es)
            np.minimum(even,np.where(d%2==0,d,8),out=even)
            np.minimum(odd,np.where(d%2==1,d,7),out=odd)
        sig |= ((even.astype(np.uint16)-2)//2) << (4*j)
        sig |= ((odd.astype(np.uint16)-3)//2) << (4*j+2)
    ids = np.flatnonzero(good)
    key = (tab.ravel()[ids]<<np.uint64(12)) | sig.ravel()[ids].astype(np.uint64)
    keys,first,counts = np.unique(key,return_index=True,return_counts=True)
    for key,i,n in zip(keys.tolist(),ids[first].tolist(),counts.tolist()):
        hist[key] += n
        if key not in example:
            example[key] = (h0,h1)+tuple(int(x)+1 for x in np.unravel_index(i,shape))
print("boundary witnesses",len(R),"local cycles",len(local),"raw profiles",len(hist),flush=True)

keys = np.array(list(hist),dtype=np.uint64)
freq = np.array(list(hist.values()),dtype=np.int64)
m0 = keys >> np.uint64(12)
def distances(s):
    ev = np.array([2+2*((s>>(4*i))&3) for i in range(3)],dtype=np.uint8)
    od = np.array([3+2*((s>>(4*i+2))&3) for i in range(3)],dtype=np.uint8)
    return ev,od
ev0,od0 = distances((keys&np.uint64(4095)).astype(np.int32))
def eligible(ev,od):
    # A short odd closed walk is equivalent to a short odd simple cycle.
    ok = np.all(ev+od>=9,axis=0) & (od.sum(axis=0)>=9)
    for i in range(3):
        ok &= od[i]+ev[(i+1)%3]+ev[(i+2)%3]>=9
    return ok

tot = Counter()
hits = []
for bd in combinations_with_replacement(range(1,7),3):
    ev,od = ev0.copy(),od0.copy()
    for i,h in enumerate(bd):
        target = od if h%2 else ev
        np.minimum(target[i],h,out=target[i])
    use = np.flatnonzero(eligible(ev,od))
    if not len(use):
        continue
    allowed = sum(1<<j for j,t in enumerate(R)
                  if all(possible(h,int(T[t[u],t[v]])) for (u,v),h in zip(B,bd)))
    masks = m0[use] & np.uint64(allowed)
    # Combine identical profiles after imposing the boundary. Keep an actual
    # cap representative, not just a projected boundary coloring.
    s = np.zeros(len(use),dtype=np.uint32)
    for i in range(3):
        s |= (ev[i,use].astype(np.uint32)//2-1)<<(4*i)
        s |= ((od[i,use].astype(np.uint32)-1)//2)<<(4*i+2)
    pack = (masks<<np.uint64(12)) | s.astype(np.uint64)
    _,first,inv = np.unique(pack,return_index=True,return_inverse=True)
    count = np.zeros(len(first),dtype=np.int64)
    np.add.at(count,inv,freq[use])
    orig = use[first]
    masks,ev,od = masks[first],ev[:,orig],od[:,orig]
    capn = int(count.sum())
    disjoint = valid_disjoint = 0
    for m in np.unique(masks):
        src = np.flatnonzero(masks==m)
        dst = np.flatnonzero((masks&m)==0)
        if not len(dst):
            continue
        disjoint += int(count[src].sum())*int(count[dst].sum())
        e2,o2 = ev[:,dst],od[:,dst]
        for i in src:
            ok = eligible(np.minimum(ev[:,i,None],e2),np.minimum(od[:,i,None],o2))
            valid_disjoint += int(count[i])*int(count[dst[ok]].sum())
            if ok.any() and len(hits)<8:
                j = dst[np.flatnonzero(ok)[0]]
                hits.append((bd,example[int(keys[orig[i]])],example[int(keys[orig[j]])]))
    tot.update(caps=capn, individually_unresolved=int(count[masks==0].sum()),
               ordered_pairs=capn**2, disjoint=disjoint, eligible_disjoint=valid_disjoint)
    print(bd,"caps",capn,"profiles",len(count),"disjoint",disjoint,
          "odd-girth-eligible disjoint",valid_disjoint,flush=True)
print("TOTAL",dict(tot),"representatives needing full rational LP",hits)
```
