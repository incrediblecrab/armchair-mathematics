```python
from math import gcd, isqrt
from fractions import Fraction
from collections import Counter
import numpy as np

# For R=2^k, k>=3, q >= 8 times the product of the first k-2 odd primes.
# At k=8 this already gives q/R^2 > 16, increasing thereafter.
T = 16
assert 8*3*5*7*11*13*17 > T*256**2
cap = T*128**2
prime = np.ones(cap+1, dtype=bool)
prime[:2] = False
for p in range(2, isqrt(cap)+1):
    if prime[p]:
        prime[p*p::p] = False
Rtab = np.ones(cap+1, dtype=np.int64)
Rtab[4::4] *= 2
Rtab[8::8] *= 2
for p in np.flatnonzero(prime)[1:]:
    Rtab[p::p] *= 2

def b(m):
    j = m//2
    return j*(3*j + (1 if m%2 else -1))//2

def indices(N, q, a):
    return [n for n in range(N) if isqrt(a+n*q)**2 == a+n*q]

def sweep(qs, label):
    stats = Counter()
    best = None
    witness = None
    for q in qs:
        R = int(Rtab[q])
        stats["moduli"] += 1
        assert 32*q >= 15*R**2
        sizes = [(m, b(m)) for m in range(5, 10*R)
                 if q*((m-1)//R)**2 < b(m)]
        if not sizes:
            continue
        stats["moduli_needing_windows"] += 1
        x = np.arange(1, q+1, dtype=np.int64)
        x = x[np.gcd(x, q) == 1]
        residues = x*x % q
        order = np.argsort(residues, kind="stable")
        residues = residues[order].reshape(-1, R)
        assert np.all(residues[:, 0] == residues[:, -1])
        assert np.all(residues[1:, 0] != residues[:-1, 0])
        x = x[order].reshape(-1, R)
        x2 = x*x
        doubled = np.concatenate((x, x+q), axis=1)
        stats["class_size_pairs"] += len(x)*len(sizes)
        stats["start_size_pairs"] += x.size*len(sizes)
        for m, bm in sizes:
            h, s = divmod(m-1, R)
            y = doubled[:, s:s+R] + h*q
            diff = y*y - x2
            least = int(diff.min())
            span, rem = divmod(least, q)
            assert rem == 0
            margin = span-bm
            if best is None or margin < best:
                i, j = np.unravel_index(diff.argmin(), diff.shape)
                best = margin
                witness = (q, m, int(x[i,j]), int(y[i,j]), span, bm)
            if margin == 0:
                stats["tying_windows"] += int(np.count_nonzero(diff == bm*q))
            if margin < 0:
                i, j = np.unravel_index(diff.argmin(), diff.shape)
                a = int(x[i,j])**2
                ours, ref = indices(bm,q,a), indices(bm,24,1)
                assert len(ours) >= m and len(ref) == m-1
                print("HIT (N,q,a):", (bm,q,a), "square indices:", ours,
                      "benchmark indices:", ref, "exact counts:", (len(ours),len(ref)))
                return True
    print(label, dict(stats), "least evaluated S-b_m:", best,
          "(q,m,x,y,S,b_m):", witness, flush=True)
    return False

base = [q for q in range(1,10001) if q != 24]
extra = [q for q in range(10001,cap+1) if q <= T*int(Rtab[q])**2]
extra.sort(key=lambda q: (Fraction(q, int(Rtab[q])**2), q))
if not sweep(base, "1..10000 except 24"):
    print("Additional moduli in global ratio order:", len(extra),
          "first:", extra[0], "last:", extra[-1], "largest:", max(extra), flush=True)
    sweep(extra, "q>10000 with q/R^2 <= 16")
```
