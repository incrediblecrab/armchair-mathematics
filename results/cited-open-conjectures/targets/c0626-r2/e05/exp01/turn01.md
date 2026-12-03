```python
import itertools as it
import math
import numpy as np
from collections import Counter, defaultdict

# First exact stratum: a single, arbitrary tag at each occupied site.
# Keep the full projected witness list (including capacities 8 and 9)
# separate from this restriction.
sites = [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0),
         (0,0,1),(1,0,1),(0,1,1),(1,1,1)]
free = [3,4,5,7,8,9]
def plane(points):
    d = len(points)
    v = np.indices((10,)*d, dtype=np.int8).reshape(d,-1).T
    h = v.sum(axis=1)
    xy = (v @ np.array([s[:2] for s in points],dtype=np.int16)) % 8
    key = 64*h + 8*xy[:,0] + xy[:,1]
    good = (h <= 24) & (h % 8 == 0)
    key, v = key[good], v[good]
    ix = np.argsort(key)
    vals, starts = np.unique(key[ix], return_index=True)
    return dict(zip(vals, np.split(v[ix], starts[1:])))
lo, hi = plane(sites[:6]), plane(sites[6:])
parts = []
for L in (8,24):
    start = len(parts)
    for k,b in hi.items():
        h,r = divmod(int(k),64)
        x,y = divmod(r,8)
        a = lo.get(64*(L-h) + 8*((-x)%8) + (-y)%8)
        if a is None:
            continue
        parts.append(np.column_stack((np.repeat(a,len(b),axis=0),
                                      np.tile(b,(len(a),1)))))
    print("projected witnesses", L, sum(len(v) for v in parts[start:]), flush=True)
W = np.concatenate(parts)
assert np.all((W @ np.array(sites)) % 8 == 0)
assert np.all(np.isin(W.sum(axis=1),[8,24]))

# A monochromatic site with eight copies already gives a reserve.
W = W[np.max(W,axis=1)<=7]
power = 4**np.arange(9,-1,-1,dtype=np.int64)
pcode = (W[:,free]%2) @ (1 << np.arange(6))
P = np.zeros((64,10),dtype=np.int8)
lookup = np.zeros((64,4**10),dtype=np.bool_)
for p in range(64):
    rows = W[pcode==p]
    if not len(rows):
        continue
    P[p] = rows[0]%2
    assert np.all(rows%2 == P[p])
    arr = lookup[p]
    arr[(rows//2) @ power] = True
    # Upward closure is exactly the union of the recovered witness cuts.
    for step in power:
        u = arr.reshape(-1,4,step)
        for j in (1,2,3):
            u[:,j,:] |= u[:,j-1,:]

# Shearing both tags by affine functions of the projected coordinates
# sets the four pivot labels to zero. A rank-two tag assignment then
# specifies a codimension-two kernel on the remaining six parity bits.
# Every lower-rank kernel contains one of these.
kernels = {}
for a in range(1,64):
    for b in range(1,a):
        k = sum(1<<p for p in range(64)
                if (a&p).bit_count()%2 == (b&p).bit_count()%2 == 0)
        kernels[k] = (a,b)
K = np.array(list(kernels),dtype=np.uint64)
assert len(K)==651

def indexed(c,a,b):
    tag = [0]*10
    for j,s in enumerate(free):
        tag[s] = ((a>>j)&1) + 2*((b>>j)&1)
    dp = np.zeros((25,8,8,8,4),dtype=np.int64)
    dp[0,0,0,0,0] = 1
    for (x,y,z),t,m in zip(sites,tag,c):
        for _ in range(int(m)):
            shifted = np.roll(dp[:-1],(x,y,z),axis=(1,2,3))
            dp[1:] += shifted[...,np.arange(4)^t]
    assert int(dp[24].sum())==math.comb(47,24)
    return tag,int(dp[8,0,0,0,0]),int(dp[24,0,0,0,0])

A = np.indices((4,)*10,dtype=np.int8).reshape(10,-1).T
sums = A.sum(axis=1)
tested = even_inconclusive = 0
hist = Counter()
checked = {}
for d in (1,3,5,7,9):
    ix = np.flatnonzero(sums == (47-d)//2)
    if not len(ix):
        continue
    for ones in it.combinations(range(10),d):
        e = np.zeros(10,dtype=np.int8)
        e[list(ones)] = 1
        g = ix[((A[ix,4]+e[4])>0) & ((A[ix,5]+e[5])>0)]
        tested += len(g)
        g = g[~lookup[0,g]]
        even_inconclusive += len(g)
        if not len(g):
            continue
        base = A[g]
        flags = np.zeros(len(g),dtype=np.uint64)
        for p in range(1,64):
            # For w=2v+P, c=2a+e, w<=c iff v<=a-P*(1-e).
            sub = P[p]*(1-e)
            use = np.flatnonzero(np.all(base>=sub,axis=1))
            idx = g[use] - int(sub@power)
            flags[use] |= lookup[p,idx].astype(np.uint64) << np.uint64(p)
        words,first,mult = np.unique(flags,return_index=True,return_counts=True)
        for word,j,num in zip(words,first,mult):
            key = int(word)
            if key not in checked:
                bad = np.flatnonzero((word & K)==0)
                checked[key] = None if not len(bad) else kernels[int(K[bad[0]])]
            hist[key.bit_count()] += int(num)
            if checked[key] is not None:
                c = 2*base[j]+e
                tag,n8,n24 = indexed(c,*checked[key])
                assert n8 == n24 == 0
                print("COUNTEREXAMPLE sites, capacities, tags, N8, N24:",
                      sites,c.tolist(),tag,n8,n24,flush=True)
                raise SystemExit
print("monochromatic capacities tested:",tested,
      "needing odd-site witnesses:",even_inconclusive,
      "avoiding tag kernels:",0,
      "distinct residual parity spectra:",len(checked),flush=True)
print("histogram (#attainable parity patterns, #even-inconclusive capacities):",
      sorted(hist.items()),flush=True)

# Exact local domains for the unrestricted forty-multiplicity search.
# At fixed length, attainable XORs depend only on support and the four
# multiplicity parities: a parity choice E fits iff |E|<=h<=c-|E xor O|
# and E uses only present tags and h=|E| mod 2.
types = defaultdict(set)
local = Counter()
for m in it.product(range(8),repeat=4):
    c = sum(m)
    supp = sum(1<<t for t in range(4) if m[t])
    odd = sum(1<<t for t in range(4) if m[t]%2)
    R = [0]*(c+1)
    for E in range(16):
        if E & ~supp:
            continue
        x = 0
        for t in range(4):
            if (E>>t)&1:
                x ^= t
        for h in range(E.bit_count(),c-(E^odd).bit_count()+1,2):
            R[h] |= 1<<x
    if c>=8 and R[8]&1:
        continue
    local[c] += 1
    types[c].add(tuple(R))
print("8-free local domains (capacity, multiplicity profiles, distinct exact spectra):",
      [(c,local[c],len(types[c])) for c in sorted(local)])
```
