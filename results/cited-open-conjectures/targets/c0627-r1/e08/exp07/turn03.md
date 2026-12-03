```python
import itertools as it
import math
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
G = np.array([a+b for a in A for b in A], dtype=np.int16)
lanes = 1 << (5*np.arange(6))
pg = G @ lanes
perms = [(0,)+p+(4,) for p in it.permutations((1,2,3))]
act = np.array([[5*(c[j] if tr else r[i])+(r[i] if tr else c[j])
                 for i in range(5) for j in range(5)]
                for r in perms for c in perms for tr in (0,1)])
lut = []
for off,n in [(0,8),(8,8),(16,9)]:
    u = np.zeros((1<<n,72),np.int32)
    for m in range(1,1<<n):
        b = m & -m
        u[m] = u[m-b] | (1 << act[:,off+b.bit_length()-1])
    lut.append(u)
seen = np.zeros(1<<25,bool)
low = [[i for i in range(4096) if i.bit_count()==k] for k in range(12)]
groups = defaultdict(list)
for hi in range(8192):
    k = 11-hi.bit_count()
    if k<0: continue
    for lo in low[k]:
        h = (hi<<12)|lo
        if seen[h]: continue
        orb = np.unique(lut[0][h&255]|lut[1][(h>>8)&255]|lut[2][h>>16])
        seen[orb] = True
        cells = tuple(j for j in range(25) if h>>j&1)
        groups[cells[5:]].append((cells[:5],len(orb)))
assert seen.sum()==math.comb(25,11)
del seen
digits, lengths = {}, {}
for n in (5,6):
    d = np.array(list(it.product(range(4),repeat=n)),dtype=np.int64)
    s = d.sum(axis=1)
    ok = s>=24-3*(11-n)
    digits[n],lengths[n] = d[ok],s[ok]
def compact(z):
    out = np.zeros_like(z)
    for j in range(6):
        out |= ((z>>(5*j))&3) << (2*j)
    return out
def keys(cells):
    n = len(cells)
    z = digits[n] @ pg[list(cells)]
    t = lengths[n]
    if n==6:
        t,z = 24-t,20*int(lanes.sum())-z
    return ((t<<12)|compact(z)).astype(np.int32)
leftkeys = lru_cache(None)(keys)
lookup = np.zeros(16*4096,bool)
miss = []
for right,entries in groups.items():
    ids = keys(right)
    lookup[ids] = True
    for left,weight in entries:
        if not lookup[leftkeys(left)].any():
            miss.append((sum(1<<j for j in left+right),weight))
    lookup[ids] = False
assert len(miss)==173 and sum(w for _,w in miss)==7026
miss.sort()
print("Portable surviving H masks (row-major bit 5*i+j):",[h for h,_ in miss],flush=True)

masks = np.arange(1<<14)
sizes = np.array([int(m).bit_count() for m in masks])
comps = masks[sizes==7]
spread = np.array([sum(((i>>j)&1)<<(2*j) for j in range(6)) for i in range(64)])
cosets = spread[:,None] | (2*spread[None,:])
axes = tuple(range(1,7))
def upward(v):
    v = v.copy()
    for b in range(14):
        x = v.reshape(-1,2,1<<b)
        x[:,1] |= x[:,0]
    return v
stats, failhist, layers = Counter(),Counter(),Counter()
leftover = []
hardexample = None
for h,weight in miss:
    H = [j for j in range(25) if h>>j&1]
    L = [j for j in range(25) if not h>>j&1]
    f = np.zeros((34,)+(4,)*6,bool)
    f[(0,)*7] = True
    for j in H:
        old = f.copy()
        for d in (1,2,3):
            f[d:] |= np.roll(old[:-d],tuple(d*G[j,::-1]),axis=axes)
    f = f.reshape(34,4096)
    assert not f[24,0]
    full = np.flatnonzero(f.all(axis=1))
    layers[(int(f[16].sum()),bool(len(full)))] += weight

    # good[n,r] asks if a current selection of n cells of sum r
    # can be completed using binary heavy digits D so P=2D works
    # independently of the 64 possible even twist corrections.
    good = np.zeros((19,4096),bool)
    for n in range(0,19,2):
        good[n,2*spread] = f[24-n//2,cosets].all(axis=1)
    good = good.reshape((19,)+(4,)*6)
    for j in H:
        good[:-1] |= np.roll(good[1:],tuple(-G[j,::-1]),axis=axes)
    good = good.reshape(19,4096)
    z = np.zeros(1<<14,np.int64)
    for b,j in enumerate(L):
        z[1<<b:2<<b] = z[:1<<b]+pg[j]
    even = upward(good[sizes,compact(z)])
    ne = int(even[comps].sum())
    stats["heavy-only even, all completions"] += 3432*weight*int(even[0])
    stats["even including lights"] += ne*weight

    # At full F_t the actual twist is irrelevant even for odd P.
    # Give every selected light the same digit d; heavy low digits
    # are independent in 0..3, with their sumset given by the same f.
    viafull = np.zeros(1<<14,bool)
    for d in (1,2,3):
        # z has lanes of at most 14. Negate componentwise mod 4,
        # not as a packed integer (where carries would cross lanes).
        target = np.zeros_like(z)
        for j in range(6):
            target |= ((-d*((z>>(5*j))&31))&3)<<(2*j)
        for t in full:
            s = 96-4*t-d*sizes
            valid = (s>=0)&(s<=33)
            viafull[valid] |= f[s[valid],target[valid]]
    viafull = upward(viafull)
    ok = (even|viafull)[comps]
    nr = int((~ok).sum())
    stats["full-layer additions"] += (3432-ne-nr)*weight
    stats["unresolved"] += nr*weight
    failhist[nr] += weight
    if nr:
        first = int(comps[~ok][0])
        lm = sum(1<<j for b,j in enumerate(L) if first>>b&1)
        leftover.append((h,weight,nr,lm))
    elif hardexample is None and not even[0]:
        hardexample = (h,ne,int(viafull[comps].sum()),full.tolist())
print("F16 size and existence of a full layer -> labeled H:", sorted(layers.items()))
print("counts of labeled (H,seven lights) on the 7026 survivors:",dict(stats))
print("unresolved light completions per H -> labeled H:",sorted(failhist.items()))
print("unresolved representatives (H,orbit weight,number of completions,first light mask):",leftover)
print("one resolved H needing more than the heavy-only even test:",hardexample)
assert stats["even including lights"]+stats["full-layer additions"]+stats["unresolved"]==7026*3432
```
