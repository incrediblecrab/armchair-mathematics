```python
import itertools, math
from fractions import Fraction
from collections import Counter
import numpy as np

# Reduce to positive singletons by input flips. A zero singleton can be
# dropped: set its cost to zero, then pin it to the better of its two values.
# Pinning only projects Fourier supports, so cannot increase the maximum cost.
def masks(n):
    return np.arange(1 << n)

def walsh_matrix(n):
    x = masks(n)
    return np.array([[1 - 2*int(i & j).bit_count().__mod__(2) for j in x]
                     for i in x], dtype=np.int16)

def maximal(ss):
    out = []
    for s in sorted(ss, key=int.bit_count, reverse=True):
        if not any(s & t == s for t in out):
            out.append(s)
    return tuple(sorted(out))

def certificate(n, a, ss, den, steps=100):
    # All membership and energy tests below are exact. Use a floating-point
    # gradient only to *choose* the next mask in the rational certificate.
    rows = np.array([[(s >> i) & 1 for i in range(n)] for s in ss], dtype=int)
    q = rows.sum(axis=0)
    N = len(rows)
    for k in range(steps+1):
        assert min(q) > 0
        if sum(Fraction(int(x)**2*N, int(y)*den**2) for x,y in zip(a,q)) <= 1:
            return k
        grad = (np.array(a)/q)**2
        q += rows[np.argmax(rows @ grad)]
        N += 1
    return None

for n in range(1,5):
    M, H = 1 << n, walsh_matrix(n)
    singles = [1 << i for i in range(n)]
    seen = set()
    counts = Counter()
    failures = []
    for lo in range(0,1 << M,4096):
        w = np.arange(lo,min(lo+4096,1 << M),dtype=np.int64)
        truth = 1-2*((w[:,None] >> masks(n)) & 1).astype(np.int16)
        spec = truth @ H
        good = spec[(spec[:,singles] > 0).all(axis=1)]
        counts["positive"] += len(good)
        for row in good[good[:,M-1] == 0]:
            a = tuple(map(int,row[singles]))
            ss = maximal(map(int,np.flatnonzero(row)))
            if (a,ss) in seen: continue
            seen.add((a,ss))
            k = certificate(n,a,ss,M)
            if k is None: failures.append((a,ss))
            else: counts["most augmentation steps"] = max(counts["most augmentation steps"],k)
    print(n, dict(counts), "distinct non-full profiles",len(seen),
          "uncertified",len(failures),failures[:2])
```
