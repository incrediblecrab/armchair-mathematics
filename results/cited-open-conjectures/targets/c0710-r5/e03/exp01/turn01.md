```python
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

import numpy as np

H = 2048
pairs = [(i, j) for j in range(2, 10) for i in range(1, j)]
primes = (19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
bands = (16, 64, 256, 1024, 2048)

def square(x):
    return x >= 0 and isqrt(x)**2 == x

def coeff(i, j, h, k):
    # Substitution in the given parametrization gives D = C/A².
    return j*k*k - i*h*h, 4*h*k*(i*h-j*k)*(k-h)

# Bit n-j-1 is set if A²+nC is a quadratic residue, including zero.
# Projective reduction is exact for this sieve: rescaling (h,k) multiplies
# A²+nC by a fourth power, and a reduced pair never becomes (0,0).
project = []
tables = {ij: [] for ij in pairs}
for p in primes:
    tab = np.empty((p, p), dtype=np.uint8)
    tab[0, :] = p
    for b in range(1, p):
        tab[b, :] = (np.arange(p) * pow(b, -1, p)) % p
    project.append(tab)
    residues = {x*x % p for x in range(p)}
    reps = [(x, 1) for x in range(p)] + [(1, 0)]
    for i, j in pairs:
        masks = []
        for h, k in reps:
            A, C = coeff(i, j, h, k)
            masks.append(sum(1 << (n-j-1) for n in range(j+1, 19)
                             if (A*A+n*C) % p in residues))
        tables[i, j].append(np.array(masks, dtype=np.uint16))

def two_bits(m):
    return (m & (m - np.uint16(1))) != 0

qualified = {}
small_seen = set()
by_height = Counter()
by_sign = Counter()
slopes = exact_tests = 0
hs = np.arange(-H, H+1, dtype=np.int32)

for lo in range(1, H+1, 64):
    ks = np.arange(lo, min(lo+64, H+1), dtype=np.int32)
    ki, hi = np.nonzero(np.gcd(ks[:, None], hs[None, :]) == 1)
    hvec, kvec = hs[hi], ks[ki]
    slopes += len(hi)
    proj = [tab[kvec % p, hvec % p] for p, tab in zip(primes, project)]
    for i, j in pairs:
        T = tables[i, j]
        mask = T[0][proj[0]]
        for r in range(1, 5):
            mask &= T[r][proj[r]]
        ix = np.flatnonzero(two_bits(mask))
        mask = mask[ix]
        for r in range(5, len(primes)):
            mask &= T[r][proj[r][ix]]
            keep = two_bits(mask)
            ix, mask = ix[keep], mask[keep]

        for idx in ix:
            h, k = int(hvec[idx]), int(kvec[idx])
            A, C = coeff(i, j, h, k)
            if not A or not C:
                continue
            exact_tests += 1
            B = A*A
            if sum(square(B+n*C) for n in range(j+1, 19)) < 2:
                continue
            g = gcd(B, C)
            P, L = C//g, B//g
            height = max(abs(h), k)
            by_height[bands[bisect_left(bands, height)]] += 1
            by_sign[1 if P > 0 else -1] += 1
            if height <= 8:
                small_seen.add((i, j, h, k, P, L))
            key = i, j, P, L
            rep = height, h, k
            if key not in qualified or rep < qualified[key]:
                qualified[key] = rep

# Independent check of the signed parametrization and modular sieve.
small_oracle = set()
for i, j in pairs:
    for k in range(1, 9):
        for h in range(-8, 9):
            if gcd(h, k) != 1:
                continue
            t = Fraction(h, k)
            if j == i*t*t:
                continue
            v = 1 + 2*(i*t-j)/(j-i*t*t)
            D = (v*v-1)/i
            if D:
                xs = [1+n*D for n in range(j+1, 19)]
                if sum(square(x.numerator) and square(x.denominator) for x in xs) >= 2:
                    small_oracle.add((i, j, h, k, D.numerator, D.denominator))
assert small_seen == small_oracle

benchmark = [(n, isqrt(1+24*n)) for n in range(57) if square(1+24*n)]
assert len(benchmark) == 12
print("Benchmark (index, root):", benchmark)
degenerate = 3*len(pairs) + 2*sum(square(i*j) for i, j in pairs)
print("Reduced slopes per pair:", slopes, "pairs:", len(pairs),
      "nondegenerate pair/slopes:", slopes*len(pairs)-degenerate)
print("Nondegenerate pair/slopes reaching exact early tests:", exact_tests)
print("With two more hits by 18, counts by disjoint height bands ending at",
      bands, ":", [by_height[b] for b in bands], "by sign of D:", dict(by_sign))
print("Distinct qualifying (i,j,D):", len(qualified),
      "distinct qualifying D:", len({(P, L) for i, j, P, L in qualified}))

hist = Counter()
large_hist = Counter()
best = {}
winning_windows = 0
for (i, j, P, L), (height, h, k) in qualified.items():
    # L²(1+nD) is an integer; it is a square iff 1+nD is a rational square.
    hits = [n for n in range(j-56, 57) if square(L*(L+n*P))]
    assert all(n in hits for n in (0, i, j))
    assert sum(j < n <= 18 for n in hits) >= 2
    windows = [(bisect_right(hits, s+56)-bisect_left(hits, s), s)
               for s in range(j-56, 1)]
    winning_windows += sum(m >= 13 for m, s in windows)
    m, s = max(windows)
    hist[m] += 1
    if abs(P) > 10000:
        large_hist[m] += 1
    for label in (("all", "|numerator(D)|>10000") if abs(P) > 10000 else ("all",)):
        rank = (m, -abs(P), P > 0, -L, -height)
        if label in best and rank <= best[label][0]:
            continue
        a, q = L*(L+s*P), L*P
        cert = [(n, isqrt(a+n*q)) for n in range(57) if square(a+n*q)]
        assert len(cert) == m and all(a+n*q == x*x for n, x in cert)
        best[label] = rank, dict(count=m, i=i, j=j, h=h, k=k, D=(P, L),
                                 start=s, a=a, q=q, indices_and_roots=cert)

print("Best-window count histogram over distinct (i,j,D):", sorted(hist.items()))
print("Same histogram for |numerator(D)|>10000:", sorted(large_hist.items()))
print("Winning (i,j,D,start) tuples:", winning_windows)
for label, (_, obj) in best.items():
    print("Best exact certificate,", label, ":", obj)
```
