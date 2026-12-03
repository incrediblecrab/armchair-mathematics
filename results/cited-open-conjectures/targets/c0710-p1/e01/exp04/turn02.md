```python
from math import gcd, isqrt
from collections import Counter
import numpy as np
from sympy import primerange

K = 2048
primes = list(map(int, primerange(2, 20000)))[:K]
assert len(primes) == K
filters = []
for p in list(map(int, primerange(20000, 21000)))[:40]:
    residues = np.arange(p, dtype=np.int64)
    square = np.zeros(p, dtype=bool)
    square[residues**2 % p] = True
    filters.append((p, residues, square))

M = 1
covered = direct = 0
hist = Counter()
for k, prime in enumerate(primes, 1):
    M *= prime
    if k <= 160:
        continue
    s = 3*k - 1 - k%2
    N = (s*s - 1)//24
    top = isqrt(24*(N-1) + 1)
    benchmark = (top+5)//6 + (top+1)//6
    assert benchmark == k-1

    a = (-M*M + 2*M + 1)**2
    q = 4*M*(2*M + 1)*(M + 1)*(3*M + 1)
    roots = (abs(-M*M + 2*M + 1), 5*M*M + 4*M + 1, 7*M*M + 6*M + 1)
    assert gcd(a, q) == 1 and all(r*r == a+i*q for i, r in enumerate(roots))

    # A nonsquare modulo even one filter prime certifies an integer nonsquare.
    keep = np.ones(N, dtype=bool)
    keep[:3] = False
    idx = None
    used = 0
    for p, residues, square in filters:
        u, v = a % p, q % p
        if not v:
            continue
        if idx is None:
            allowed = square[(u + v*residues) % p]
            full, tail = divmod(N, p)
            blocks = keep[:full*p].reshape(full, p)
            np.logical_and(blocks, allowed, out=blocks)
            keep[full*p:] &= allowed[:tail]
            used += 1
            if used == 7:
                idx = np.flatnonzero(keep)
        else:
            idx = idx[square[(u + v*idx) % p]]
        if idx is not None and idx.size <= 2:
            break
    if idx is None:
        idx = np.flatnonzero(keep)

    extra = []
    for n in map(int, idx):
        x = a + n*q
        if isqrt(x)**2 == x:
            extra.append(n)
    count = 3 + len(extra)
    covered += N-3
    direct += len(idx)
    hist[count] += 1
    if extra or k in (161, 512, 1024, 2048):
        print("k, N, count, benchmark, extra:", k, N, count, benchmark, extra)
    if count > benchmark:
        print("COUNTEREXAMPLE: first", k, "primes; hit indices:", [0, 1, 2] + extra)
        break

print("Additional (k,n) pairs covered:", covered)
print("Certified by modular nonsquare:", covered-direct)
print("Remaining exact isqrt tests:", direct)
print("Histogram for this run:", sorted(hist.items()))
```
