```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial
from time import monotonic
import numpy as np

def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)

words = sorted({canon(w) for w in product(range(4), repeat=4)})
wi = {w: i for i, w in enumerate(words)}
weight = np.array([24 // factorial(4-len(set(w))) for w in words], dtype=np.int64)
proper = {i for i,w in enumerate(words) if all(w[j] != w[j-1] for j in range(4))}
pc = np.array([x.bit_count() for x in range(16)], dtype=np.uint8)
rims = ((0,1,7,3), (1,4,8,7))
faces = ((0,2,8,3),) + rims + ((0,1,6),(0,2,4),(0,4,6),(1,4,6),
                                   (2,4,8),(3,5,7),(3,5,8),(5,7,8))
FN = [set() for _ in range(9)]
for f in faces:
    for u,v in zip(f, f[1:]+f[:1]):
        FN[u].add(v)
        FN[v].add(u)
for r in rims:
    assert r[2] not in FN[r[0]] and r[3] not in FN[r[1]]

# Every coloring of the glued graph can be normalized at 0,1,4.
# Enumerate ALL rim assignments passing the three immutable stars.
# Check whether each already has a frame-only witness at every rim vertex.
frames = []
for c3,c7,c8 in product(range(4), repeat=3):
    c = [0,1,0,c3,2,None,3,c7,c8]
    if len({c3,c7,c8}) != 3 or len({0,2,c8}) != 3:
        continue
    c[5], = set(range(4)) - {c3,c7,c8}
    masks = tuple(sum(1 << x for x in {c[u] for u in ns}) for ns in FN)
    assert all(m.bit_count() >= min(3,len(ns)) for m,ns in zip(masks,FN))
    rw = tuple(tuple(c[v] for v in r) for r in rims)
    frames.append((tuple(wi[canon(w)] for w in rw),rw,masks,tuple(c)))
print("normalized star-compatible exterior rim assignments, all rim vertices already satisfied:",
      len(frames))
print("orbit pairs", sorted(Counter(tuple(''.join(map(str,words[j])) for j in ids)
                                    for ids,_,_,_ in frames).items()), flush=True)

@lru_cache(None)
def disks(p,t):
    # Ordered boundary 0,...,p-1. Peel the triangle on edge (p-1,0).
    # A two-vertex subpolygon represents only its edge, with no interior.
    if p == 2:
        return ((2,1),) if t == 0 else ()
    out = []
    end = 1 << (p-1)
    if t:
        for B in disks(p+1,t-1):
            if B[0] & end:
                continue  # reinserting the root edge would duplicate a chord
            A = list(B)
            A[0] |= end
            A[p-1] |= 1
            out.append(tuple(A))
    for k in range(1,p-1):
        a,b = k+1,p-k
        ma,mb = (1<<a)-1,(1<<b)-1
        for h in range(t+1):
            left,right = disks(a,h),disks(b,t-h)
            if not left or not right:
                continue
            R = [tuple(((s & mb)<<k) | ((s & ~mb)<<(k+h)) for s in B) for B in right]
            for A in left:
                L = tuple((s & ma) | ((s & ~ma)<<(p-a)) for s in A)
                for B in R:
                    D = list(L[:k] + (L[k]|B[0],) + B[1:b] + L[a:] + B[b:])
                    D[0] |= end
                    D[p-1] |= 1
                    out.append(tuple(D))
    return tuple(out)

profiles = Counter()
representatives = {}
total_sig = total_interior_maps = 0

def scan(n):
    t = n-4
    ds = disks(4,t)
    assert len(set(ds)) == len(ds)
    block = 4**t
    size = len(words)*block
    wid = np.repeat(np.arange(len(words),dtype=np.uint32),block)
    base = wid << 16
    colors = np.empty((n,size),dtype=np.uint8)
    colors[:4] = np.repeat(np.array(words,dtype=np.uint8).T,block,axis=1)
    z = np.arange(size,dtype=np.uint32) % block
    for j in range(t):
        colors[j+4] = (z >> (2*j)) & 3
    bits = np.uint8(1) << colors
    M = np.empty((1<<n,size),dtype=np.uint8)
    M[0] = 0
    for s in range(1,1<<n):
        bit = s & -s
        np.bitwise_or(M[s^bit],bits[bit.bit_length()-1],out=M[s])
    threshold = np.array([min(3,s.bit_count()) for s in range(1<<n)],dtype=np.uint8)
    good = pc[M] >= threshold[:,None]
    nsig = nmaps = 0
    local = Counter()
    for adj in ds:
        assert sum(s.bit_count() for s in adj) == 2*(3*n-7)
        if t:
            ok = good[adj[4]].copy()
            for s in adj[5:]:
                ok &= good[s]
            ix = np.flatnonzero(ok)
        else:
            ix = np.arange(size)
        # Exact set of (rim word, four open-neighborhood masks).
        # Only the rim is palette-normalized; unused colors in the interior
        # are unrestricted. Thus all labeled signatures are recovered by
        # relabeling, with exactly weight[w] copies per normalized signature.
        keys = base[ix].copy()
        for j in range(4):
            keys |= M[adj[j],ix].astype(np.uint32) << (4*j)
        S = np.unique(keys)
        ids,first,counts = np.unique(S >> 16,return_index=True,return_counts=True)
        nsig += int(counts @ weight[ids])
        nmaps += int(weight[wid[ix]].sum())
        support = sum(1 << int(i) for i in ids)
        local[support] += 1
        if support not in representatives:
            representatives[support] = (adj,{int(i):int(S[q]) & 65535 for i,q in zip(ids,first)})
    profiles.update(local)
    print("order, oriented disks, word-support classes, labeled distinct signatures summed over disks,"
          " interior-valid labeled maps:", n,len(ds),len(local),nsig,nmaps,flush=True)
    return nsig,nmaps

start = monotonic()
for n in range(4,11):
    s,m = scan(n)
    total_sig += s
    total_interior_maps += m

def add_signature(masks,degs,r,actual,idx,adj,sig):
    w = words[idx]
    rename = dict(zip(w,actual))
    rename.update(zip(sorted(set(range(4))-rename.keys()),
                      sorted(set(range(4))-set(rename.values()))))
    for j,v in enumerate(r):
        old = (sig >> (4*j)) & 15
        masks[v] |= sum(1<<rename[k] for k in range(4) if (old>>k)&1)
        degs[v] += adj[j].bit_count()-2

# Projection to word support is lossless here: all star-compatible exterior
# assignments above have a witness even with ZERO help from either cap.
# Still explicitly union real signature masks and use the exact glued degrees
# for a representative witness in every nonempty support-class pair.
hist, proper_hist = Counter(), Counter()
empty, tight = [], None
for p,mp in profiles.items():
    for q,mq in profiles.items():
        matches = [f for f in frames if ((p >> f[0][0]) & (q >> f[0][1]) & 1)]
        mult = mp*mq
        hist[len(matches)] += mult
        proper_hist[sum(i in proper and j in proper for (i,j),_,_,_ in matches)] += mult
        if not matches:
            empty.append((p,q,representatives[p][0],representatives[q][0]))
            continue
        ids,rw,ms,c = matches[0]
        masks,deg = list(ms),list(map(len,FN))
        for prof,r,w,i in zip((p,q),rims,rw,ids):
            adj,sigs = representatives[prof]
            add_signature(masks,deg,r,w,i,adj,sigs[i])
        assert all(m.bit_count() >= min(3,d) for m,d in zip(masks,deg))
        entry = (len(matches),p,q,representatives[p][0],representatives[q][0],c,tuple(masks))
        if tight is None or entry < tight:
            tight = entry
print("total oriented disks, ordered pairs, distinct word-support classes:",
      sum(profiles.values()),sum(profiles.values())**2,len(profiles))
print("total labeled signatures, total interior-valid maps:",total_sig,total_interior_maps)
print("histogram #compatible normalized exterior rim assignments -> ordered pairs",sorted(hist.items()))
print("same histogram with adjacent-distinct words only",sorted(proper_hist.items()))
print("empty support pairs",len(empty),"first",empty[:1])
print("tightest nonempty (multiplicity of frame choices, support bits, cap adjacency bitsets,"
      " frame coloring, union masks)",tight)
print("word bit order",[''.join(map(str,w)) for w in words])
print("elapsed seconds",round(monotonic()-start,1))
```
