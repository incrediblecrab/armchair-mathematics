```python
from collections import Counter
from math import isqrt
import numpy as np
from sympy import primerange

def b(k):
    r = 3*k - (1 if k % 2 == 0 else 2)
    return (r*r - 1) // 24

# Find a cutoff c beyond which D_k = q_k/2 >= 2^(10k) by induction.
qs = [8]
for k, p in enumerate(map(int, primerange(3, 10000)), 1):
    qs.append(qs[-1] * p)
    if k >= 512 and qs[k] // 2 >= 1 << (10*k):
        break
else:
    raise AssertionError("cutoff not reached")
c = k
print("cutoff k, last prime, bit_length(D_k), 10k:",
      c, p, (qs[c] // 2).bit_length(), 10*c)

# Constants for a uniform Gram-matrix obstruction beyond the cutoff.
factors = [4] + list(map(int, primerange(3, 257)))
bins = Counter((f-1).bit_length() for f in factors)  # ceil(log2(f))
score = sum(count * (10-j)**2 for j, count in bins.items())
print("ceil-log2 bins for factors <= 256:", sorted(bins.items()))
print("Gram lower numerator / 100:", score, "upper bound: 29/4")
assert 4*score > 29*100

# Extend the direct counts. A nonsquare modulo any sieve prime is
# certainly not an integer square; test every survivor with isqrt.
sieves = []
for ell in list(map(int, primerange(10000, 11000)))[:16]:
    z = np.arange(ell, dtype=np.int64)
    residues = np.zeros(ell, dtype=bool)
    residues[z*z % ell] = True
    sieves.append((ell, residues))

benchmark = [0]
for n in range(b(c-1)):
    t = 1 + 24*n
    benchmark.append(benchmark[-1] + (isqrt(t)**2 == t))

hist = Counter()
terms = survivors = 0
for k in range(257, c):
    N, q = b(k), qs[k]
    assert benchmark[N] == k-1
    idx = np.arange(N, dtype=np.int64)
    for ell, residues in sieves:
        idx = idx[residues[(1 + (q % ell)*idx) % ell]]
    hits = []
    for n in map(int, idx):
        t = 1 + n*q
        x = isqrt(t)
        if x*x == t:
            hits.append((n, x))
    assert hits[0] == (0, 1)
    if len(hits) > 1:
        print("k, N, all (index, root) hits:", k, N, hits)
    if len(hits) >= k:
        print("COUNTEREXAMPLE: N, q, a, benchmark:", N, q, 1, benchmark[N])
    terms += N
    survivors += len(idx)
    hist[len(hits)] += 1
print("range, last N, progressions, terms, exact isqrts, hit histogram:",
      (257, c-1), b(c-1), sum(hist.values()), terms, survivors, sorted(hist.items()))
```
