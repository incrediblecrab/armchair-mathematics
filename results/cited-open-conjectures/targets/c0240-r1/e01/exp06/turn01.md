```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np

def rot(x, j, n):
    return ((x << j) | (x >> (n-j))) & ((1 << n)-1)

def unions(xs):
    a = np.zeros(1, dtype=np.int32)
    for x in xs:
        a = np.concatenate((a, a | x))
    return a

@lru_cache(None)
def rule(two, p):
    k = 14 if two else 7
    y = np.arange(1 << k, dtype=np.int32)
    orbit = np.zeros(len(y), dtype=bool)
    compatible = (y & 1) != 0
    for j in range(7):
        line = rot(11, j, 7) | ((1 << (7+j)) if two else 0)
        ph = rot(p & 127, j, 7) | (rot(p >> 7, j, 7) << 7)
        orbit |= (y & line) == line
        compatible &= (y & ph) != 0
    g = orbit | compatible
    c = g.astype(np.int32)
    for j in range(k):
        a = c.reshape(-1, 2, 1 << j)
        a[:,1,:] -= a[:,0,:]
    return g, orbit, c

for m in (1, 2):
    n = 7*m
    x = np.arange(1 << n, dtype=np.int32)
    pc = np.array([i.bit_count() for i in range(1 << n)], dtype=np.int32)
    pow2 = np.left_shift(np.int64(1), np.arange(n+1, dtype=np.int64))
    for s in range(m):
        stats, best = Counter(), {}
        for b in range(1, (1 << n)-1):
            if any(rot(b, j, n) < b for j in range(1,n)):
                continue
            h = [j*m for j in range(7)]
            w = h + ([j+s for j in h] if s else [])
            bw = [rot(b,j,n) for j in w]
            A = bw[0] | bw[1] | bw[3] | (bw[7] if s else 0)
            p = sum(1 << j for j,v in enumerate(bw) if (v & A) == v)
            g, orbit, c = rule(bool(s), p)
            u = unions(bw[:7])
            if s:
                u = (unions(bw[7:])[:,None] | u[None,:]).ravel()
            N = int(c @ pow2[n-pc[u]])
            star = 1 << (n-b.bit_count())

            # Independent check on physical subsets; separate gains and losses.
            y = np.zeros(len(x), dtype=np.int32)
            for j,v in enumerate(bw):
                y |= ((x & v) == v).astype(np.int32) << j
            inside = (x & b) == b
            f = g[y]
            gain = int(np.count_nonzero(f & ~inside))
            loss = int(np.count_nonzero(~f & inside))
            added = int(np.count_nonzero(f & ~orbit[y]))
            assert N == int(f.sum()) == star + gain - loss
            stats["necklaces"] += 1
            stats["above" if N > star else "equal" if N == star else "below"] += 1
            if gain:
                stats["genuine_orbit"] += 1
                stats["genuine_ties"] += N == star
            if gain and added:
                stats["both_parts_contribute"] += 1
            for label, ok in (("genuine",gain), ("genuine_completed",gain and added),
                              ("strict_completed",gain and added and N < star)):
                if not ok:
                    continue
                ratio = Fraction(N,star)
                if label not in best or ratio > best[label][0]:
                    best[label] = (ratio, [i for i in range(n) if b>>i&1],
                                   N, star, gain, loss, added, p)
            if N > star:
                print("COUNTEREXAMPLE",m,s,b,N,star,gain,loss,flush=True)
                break
        print("m,s",m,s,dict(stats),flush=True)
        for label, row in best.items():
            print(label, "(ratio, B, N, star, gain, loss, added to orbit, P0 mask)",row)
```
