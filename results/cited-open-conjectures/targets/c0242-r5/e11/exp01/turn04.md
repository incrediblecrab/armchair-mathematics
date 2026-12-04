```python
from itertools import product
from math import comb
from time import monotonic
import numpy as np

n, low = 8215, 2577
primes = (5623, 5591, 5581, 5573, 5569)
A = [((-1)**i * comb(n,i), (-1)**i * comb(n-2,i-1))
     for i in range(low, n-min(primes)+1)]
W = {p: np.array([(u%p,v%p) for u,v in A], dtype=np.int32) for p in primes}

def row(p, a, b):
    return W[p][a-low:b-low]

def sums(C):
    a = np.zeros((1,C.shape[1]), dtype=np.int32)
    for c in C:
        a = np.concatenate((a-c,a,a+c))
    return a

def decode(ids, width):
    out = np.empty((len(ids),width), dtype=np.int8)
    for j in range(width):
        out[:,j] = ids%3-1
        ids = ids//3
    return out

def key(S,p):
    return (S[:,0]%p)*p + S[:,1]%p

def smalltable(p,C):
    keys = key(sums(C),p)
    order = np.argsort(keys,kind="stable").astype(np.int32)
    bits = np.zeros((p*p+7)//8,dtype=np.uint8)
    np.bitwise_or.at(bits,keys>>3,(1<<(keys&7)).astype(np.uint8))
    return p,keys[order],order,bits

def smallmatches(K,tab):
    p,keys,order,bits = tab
    q = key(-K,p)
    h = np.flatnonzero((bits[q>>3]>>(q&7))&1)
    if not len(h):
        return h,h
    k = q[h]
    lo = keys.searchsorted(k)
    cnt = keys.searchsorted(k,side="right")-lo
    assert cnt.min() >= 1
    if cnt.max() == 1:
        return h,order[lo]
    s = np.repeat(lo-np.cumsum(cnt)+cnt,cnt)+np.arange(cnt.sum())
    return np.repeat(h,cnt), order[s]

# Every anchor fixes all positions through 2594. For t=2577 first
# exhaust the 5623 row through 2592, before assigning the next two trits.
P = 5623
L = sums(row(P,2578,2585))
h,r = smallmatches(L+row(P,2577,2578),smalltable(P,row(P,2585,2593)))
prefix = np.column_stack((np.ones(len(h),dtype=np.int8),decode(h,7),decode(r,8)))
assert len(prefix)==2 and not np.any((prefix @ row(P,2577,2593))%P)
anchors = {
    2594: [(0,)*17+(1,)],
    2593: [(0,)*16+(1,x) for x in (-1,0,1)],
    2577: [tuple(w)+s for w in prefix.tolist() for s in product((-1,0,1),repeat=2)]
}

# Split the 30 free trits 2595..2624 into two words of length 15.
# A direct-address head and one link per right word preserve every
# residue collision. Store both primes' contributions in the digit tables.
P,Q = 5591,5581
C = np.column_stack((row(P,2595,2625),row(Q,2595,2625)))
L0,L1 = sums(C[:10]),sums(C[10:15])
R0,R1 = sums(C[15:24]),sums(C[24:])
head = np.full(P*P,-1,dtype=np.int32)
link = np.empty(len(R0)*len(R1),dtype=np.int32)
k0 = key(R0,P)
o = np.argsort(k0,kind="stable").astype(np.int32)
eq = k0[o[:-1]] == k0[o[1:]]
first,last = o[np.r_[True,~eq]],o[np.r_[~eq,True]]
src,dst = o[:-1][eq],o[1:][eq]
for j,x in enumerate(R1):
    off = j*len(R0)
    k = key(R0[first]+x,P)
    link[off+last] = head[k]
    link[off+src] = off+dst
    head[k] = off+first
del k0,o,eq

nexttab = smalltable(Q,row(Q,2625,2635))
later = [(p,a,b,smalltable(p,row(p,a,b)))
         for p,a,b in [(5573,2635,2643),(5569,2643,2647)]]

def solve_anchor(anchor):
    a = np.array(anchor,dtype=np.int8)
    K = np.r_[a @ row(P,low,2595),a @ row(Q,low,2595)]
    counts = [0,0,0,0]
    triples = []
    for j,x in enumerate(L1):
        left = L0+(K+x)
        ids = head[key(-left,P)]
        ix = np.flatnonzero(ids>=0)
        ids = ids[ix]
        while len(ix):
            counts[0] += len(ix)
            hi,lo = np.divmod(ids,len(R0))
            known = left[ix,2:]+R0[lo,2:]+R1[hi,2:]
            h,z = smallmatches(known,nexttab)
            if len(h):
                triples.append(np.column_stack((j*len(L0)+ix[h],ids[h],z)).astype(np.int32))
            ids = link[ids]
            more = ids>=0
            ix,ids = ix[more],ids[more]
    if not triples:
        return counts,[]
    i,j,k = np.concatenate(triples).T
    S = np.column_stack((np.broadcast_to(a,(len(i),len(a))),
                         decode(i,15),decode(j,15),decode(k,10)))
    counts[1] = len(S)
    assert not np.any((S[:,:2625-low] @ row(P,low,2625))%P)
    assert not np.any((S @ row(Q,low,2635))%Q)
    for d,(p,start,end,tab) in enumerate(later,2):
        hit,word = smallmatches(S @ row(p,low,start),tab)
        S = np.column_stack((S[hit],decode(word,end-start)))
        counts[d] = len(S)
        if not len(S):
            break
        assert not np.any((S @ row(p,low,end))%p)
    return counts,S.tolist()

start = monotonic()
for t in (2594,2593,2577):
    total = np.zeros(4,dtype=np.int64)
    for j,a in enumerate(anchors[t]):
        if monotonic()-start > 250:
            print("time boundary before anchor",t,j,"of",len(anchors[t]),flush=True)
            raise SystemExit
        counts,remaining = solve_anchor(a)
        total += counts
        print("t, anchor, counts at 5591/5581/5573/5569:",
              t,j,counts,flush=True)
        if remaining:
            print("modular survivors only, starting at index 2577:",remaining,flush=True)
    print("complete branch",t,"totals",total.tolist(),flush=True)
```
