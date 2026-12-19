```python
from itertools import combinations, product, islice
from collections import Counter
import numpy as np

# Test reduced tables before enumerating their lifts. No assumption on
# the six fibers, their quotient, or their kernel. Keep all 12 formal
# types: a core is any n of them with b_i >= 24, hence three disjoint
# packets of eight reduced terms per core type. A zero-sum of 4 or 20
# packets in C4^5 gives a reduced 32- or 160-sum, respectively.
#
# Equal parities of two core types give a 4-packet zero-sum (2+2).
# Otherwise their distinct parities have affine rank r. Normalize an
# affine basis to 0,e_1,...,e_r. In the 5-r transverse coordinates the
# C4 labels are 2*h_i. Translation and shears can set h=0 on the basis.
# Enumerate ALL transverse assignments on the remaining core types.
#
# For an odd-selection support U of size w, use one packet at each
# type in U and two packets at each type in Z; overlap is allowed.
# If U has xor zero in (parity,h), its C4 sum is even and has zero
# transverse component. If Sigma_z(parities) fills F2^r, Z of size
# z=(20-w)/2 cancels the carry whatever the first r high bits are.

LO = [np.uint32(x) for x in
      (0x55555555, 0x33333333, 0x0f0f0f0f, 0x00ff00ff, 0x0000ffff)]

def layers(rows):
    a = np.array(rows, dtype=np.uint32)
    N, n = a.shape
    d = np.zeros((N, n+1), dtype=np.uint32)
    d[:, 0] = 1
    for i in range(n):
        t = d[:, :i+1].copy()
        for bit, lo in enumerate(LO):
            s = 1 << bit
            flipped = ((t & lo) << s) | ((t >> s) & lo)
            t = np.where((a[:, i:i+1] & s) != 0, flipped, t)
        d[:, 1:i+2] |= t
    return d

def configurations(n, r):
    basis = (0,) + tuple(1 << i for i in range(r))
    free = sorted(set(range(1 << r)) - set(basis))
    k = n-len(basis)
    for extra in combinations(free, k):
        for h in product(range(1 << (5-r)), repeat=k):
            yield basis + tuple(x | (y << r) for x, y in zip(extra, h))

# Check the vectorized exact distinct-index recurrence independently.
for row in [(0,1,2,4,8,16,3,17), (0,1,2,4,8,19,21,30)]:
    got = layers([row])[0]
    for j in range(len(row)+1):
        want = 0
        for C in combinations(row,j):
            x = 0
            for v in C:
                x ^= v
            want |= 1 << x
        assert int(got[j]) == want

for n in range(8,13):
    for r in range(3,6):
        if n > 1 << r:
            continue
        H = Counter()
        missed = None
        gen = configurations(n,r)
        full = np.uint32((1 << (1 << r))-1)
        while rows := list(islice(gen, 1024)):
            ext = layers(rows)
            raw = ext.copy()
            for s in range(1 << r, 32, 1 << r):
                raw |= ext >> s
            raw &= full
            reason = np.zeros(len(rows), dtype=np.int16)
            if n >= 10:
                reason[(raw[:,10] & 1) != 0] = 1   # 10 doubled packets
            for w in range(4,n+1,2):
                z = (20-w)//2
                if z <= n:
                    ok = ((ext[:,w] & 1) != 0) & (raw[:,z] == full)
                    reason[(reason == 0) & ok] = w
            counts = np.bincount(reason, minlength=13)
            H.update({i:int(c) for i,c in enumerate(counts) if c})
            if missed is None and counts[0]:
                missed = rows[int(np.flatnonzero(reason == 0)[0])]
        print("core, rank, normalized configurations:", n,r,sum(H.values()),
              "screen outcomes (0=unresolved,1=pure double,else odd support size):",
              sorted(H.items()), "first unresolved:", missed, flush=True)
```
