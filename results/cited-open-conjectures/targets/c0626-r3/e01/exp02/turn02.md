```python
from itertools import product, combinations
from math import comb
import numpy as np

# For a square indexed 00,01,10,11, bit a*q+b records the two
# horizontal coordinates. The two tables distinguish sum(d)=0,q mod 2q.
def square_tables(q):
    dtype = np.uint64 if q == 8 else np.uint16
    tabs = [np.zeros((q,)*8, dtype=dtype) for _ in range(2)]
    for d in product(range(1-q, q), repeat=4):
        h = sum(d)
        if h % q:
            continue
        a, b = (d[2]+d[3]) % q, (d[1]+d[3]) % q
        need = tuple(k for v in d for k in (max(v,0), max(-v,0)))
        tabs[(h//q) % 2][need] |= dtype(1 << (a*q+b))
    for arr in tabs:
        for i in range(8):
            np.bitwise_or.accumulate(arr, axis=i, out=arr)
    return [arr.ravel() for arr in tabs]

lo4, hi4 = square_tables(4)
digits = np.array(list(product(range(4), repeat=8)), dtype=np.int64)
rev = [1,0,3,2,5,4,7,6]
swap4 = digits[:,rev] @ (4**np.arange(7,-1,-1))
sizes = digits.sum(axis=1)
normal = lo4.astype(np.uint32) | (hi4.astype(np.uint32) << 16)
mate = hi4[swap4].astype(np.uint32) | (lo4[swap4].astype(np.uint32) << 16)

def grouped(table):
    result = []
    for t in range(25):
        ids = np.flatnonzero((sizes == t) & ((hi4 & 1) == 0))
        ids = ids[np.argsort(table[ids], kind="stable")]
        parts = np.split(ids, np.flatnonzero(np.diff(table[ids]))+1)
        result.append([(table[v[0]],v) for v in parts if len(v)])
    return result

left, right = grouped(normal), grouped(mate)
def omitted_pairs(t):
    for i in range(max(0,t-24), min(t,24)+1):
        for l, li in left[i]:
            for r, ri in right[t-i]:
                if not int(l & r):
                    yield np.repeat(li,len(ri)), np.tile(ri,len(li))

# At q=8 an omitted target implies omission at q=4 for the floor-halved
# capacities: otherwise double a successful imbalance vector.
# Lift only those coarse omissions, testing every possible set of low bits.
lo8, hi8 = square_tables(8)
w = 8**np.arange(7,-1,-1)
baseL, baseR = 2*(digits @ w), 2*(digits[:,rev] @ w)
def offsets(n):
    bits = np.zeros((comb(16,n),16), dtype=np.int64)
    for i, inds in enumerate(combinations(range(16),n)):
        bits[i,list(inds)] = 1
    return bits[:,:8] @ w, bits[:,8:][:,rev] @ w

for total in (57,56):
    candidates = misses = 0
    example = None
    for t in range((total-16+1)//2,25):
        n = total-2*t
        if not 0 <= n <= 16:
            continue
        dl, dr = offsets(n)
        pairs = list(omitted_pairs(t))
        if not pairs:
            continue
        ls = np.concatenate([p[0] for p in pairs])
        rs = np.concatenate([p[1] for p in pairs])
        candidates += len(ls)*len(dl)
        step = max(1,150000//len(dl))
        m = 0
        for start in range(0,len(ls),step):
            stop = min(start+step,len(ls))
            a = baseL[ls[start:stop],None] + dl
            b = baseR[rs[start:stop],None] + dr
            # Negating the right imbalances negates both horizontal sums;
            # their parity must be opposite to the left half's parity.
            bad = ((lo8[a] & hi8[b]) | (hi8[a] & lo8[b])) == 0
            m += int(bad.sum())
            if example is None and np.any(bad):
                i,j = np.argwhere(bad)[0]
                example = (np.unravel_index(int(a[i,j]),(8,)*8),
                           tuple(np.array(np.unravel_index(int(b[i,j]),(8,)*8))[rev]))
        misses += m
        print("q8 total",total,"coarse total",t,"coarse omissions",len(ls),
              "lifts",len(ls)*len(dl),"lift omissions",m,flush=True)
    count = sum((-1)**j*comb(16,j)*comb(total-8*j+15,15)
                for j in range(total//8+1))
    print("q8 total",total,"all ordered profiles",count,
          "surviving coarse filter",candidates,"exact omissions",misses,
          "first omission",None if example is None else
          tuple(tuple(map(int,h)) for h in example),flush=True)
```
