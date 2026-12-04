```python
import numpy as np
from itertools import product
from math import comb

# Test whether any 14 types in six successive full buckets supply a
# 24-term high-only zero. A positive result would let such a block be
# peeled from either end and would extend the exhaustive rank-11 result.
P = (1, 3, 5, 7)
moves = []
for m in range(16):
    ps = [p for j,p in enumerate(P) if m >> j & 1]
    trans = set()
    for xs in product(range(4), repeat=len(ps)):
        ell = sum(xs)
        b = sum(x for p,x in zip(ps,xs) if p & 2) % 4
        c = sum(x for p,x in zip(ps,xs) if p & 4) % 4
        trans.add((ell,b,c))
    moves.append(sorted(trans))

# Exact profile for the first five buckets: each uint64 records all
# attainable lengths (at most 60) for the two pending residues.
H = np.zeros((4,4,1), dtype=np.uint64)
H[0,0,0] = 1
cards = np.array([0], dtype=np.uint8)
for i in range(5):
    M = len(cards)
    K = np.zeros((4,4,16*M), dtype=np.uint64)
    for m,trans in enumerate(moves):
        out = K[:,:,m*M:(m+1)*M]
        for ell,h,c in trans:
            for b in range(4):
                out[(b+h)%4,c] |= H[(-ell)%4,b] << ell
    H = K
    cards = np.concatenate([cards + m.bit_count() for m in range(16)])
M = len(cards)

# signature is the set of locally attainable lengths 0,4,...,72.
# Only the final shift can cross the uint64 boundary.
front = [dict() for _ in range(25)]
hist24 = np.zeros(25,dtype=np.int64)
totals = np.zeros(25,dtype=np.int64)
def insert(layer,s,mask):
    if any((v & s) == v for v in layer):
        return
    for v in [v for v in layer if (v & s) == s]:
        del layer[v]
    layer[s] = mask

for m,trans in enumerate(moves):
    lo = np.zeros(M,dtype=np.uint64)
    hi = np.zeros(M,dtype=np.uint64)
    for ell,h,c in trans:
        if c:
            continue
        src = H[(-ell)%4,(-h)%4]
        lo |= src << ell
        if ell:
            hi |= src >> (64-ell)
    sig = np.zeros(M,dtype=np.int32)
    for j in range(19):
        word = lo if j < 16 else hi
        sig |= (((word >> (4*j % 64)) & 1).astype(np.int32) << j)
    k = cards + m.bit_count()
    totals += np.bincount(k,minlength=25)
    hist24 += np.bincount(k[(sig & (1<<6)) == 0],minlength=25)
    tags, ix = np.unique((k.astype(np.int32)<<19) | sig,return_index=True)
    order = sorted(range(len(tags)),key=lambda i:(int(tags[i]) & ((1<<19)-1)).bit_count())
    for i in order:
        tag = int(tags[i])
        insert(front[tag>>19],tag & ((1<<19)-1),m*M+int(ix[i]))

assert list(totals) == [comb(24,k) for k in range(25)]
print("six-bucket supports avoiding a high-only 24-zero, k:count",
      {k:int(v) for k,v in enumerate(hist24) if v},flush=True)
for k in range(25):
    forced = (1<<19)-1
    for s in front[k]:
        forced &= s
    print("k",k,"minimal signatures",len(front[k]),
          "universally attained lengths",[4*j for j in range(1,19) if forced>>j&1])
if hist24[14]:
    s,m = next((s,m) for s,m in front[14].items() if not (s>>6&1))
    print("14-type obstruction to peeling, masks",
          [p<<i for i in range(6) for j,p in enumerate(P) if m>>(4*i+j)&1],
          "exact attainable multiples of 4",[4*j for j in range(19) if s>>j&1])

# A four-coordinate terminal block completes 6*b+4 suffix coordinates.
# Combine local zeros without allowing cancellation across blocks.
Q = [p<<i for i in range(4) for p in P if p<<i < 16]
tail = [dict() for _ in range(len(Q)+1)]
def small(mask):
    dp = {(0,0):1}
    for i in range(4):
        m = sum(1<<j for j,p in enumerate(P) if p<<i in mask)
        nd = {}
        for (a,b),v in dp.items():
            for e,h,c in moves[m]:
                if (a+e)%4 == 0:
                    key = ((b+h)%4,c)
                    nd[key] = nd.get(key,0) | (v<<e)
        dp = nd
    bits = dp.get((0,0),0)
    return sum(((bits>>(4*j))&1)<<j for j in range(1+3*len(mask)//4))
for a in range(1<<len(Q)):
    vs = {v for j,v in enumerate(Q) if a>>j&1}
    insert(tail[len(vs)],small(vs),a)
def mink(x,y):
    z = 0
    while x:
        b = x & -x
        z |= y << (b.bit_length()-1)
        x ^= b
    return z
# Keep inclusion-minimal length sets at each cardinality. This is exact
# for the restricted test, since Minkowski addition preserves inclusion.
D = tail
for blocks in range(1,8):
    r = 6*blocks+5
    n = (7*r-5)//3
    nxt = [dict() for _ in range(len(D)+24)]
    for i,di in enumerate(D):
        for j,fj in enumerate(front):
            layer = nxt[i+j]
            for x in di:
                for y in fj:
                    insert(layer,mink(x,y),None)
    D = nxt
    bad = [s for s in D[n] if not (s>>r&1)]
    print("r",r,"partition test minimal signatures",len(D[n]),
          "without target",len(bad),
          "smallest guaranteed maximum locally constructible length",
          4*min(s.bit_length()-1 for s in D[n]),flush=True)
```
