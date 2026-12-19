```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
import numpy as np

# If all three inequalities hold, every pair of distinct positive roots in
# [x,y] has sum divisible by 8. Three odd roots cannot have this property.
def uniform(P):
    lo8, hi8, hi7 = prod(P[:8]), prod(P[-8:]), prod(P[-7:])
    return (P[0] > 3 and 162*hi7 < 2*lo8
            and 6*hi8 < 8*lo8 - 162*hi7
            and 8*hi8 + 162*hi7 < 10*lo8)

# With P[0] >= L and P[-1]/P[0] <= c, these imply uniform(P).
L, X, c = 2**15, 2**24, Fraction(1027, 1000)
err = 162*c**7/L
assert err < 2 and 6*c**8 + err < 8 and 8*c**8 + err < 10

# Dusart's prime interval bound: p_next <= p*(1+1/(2 log(p)^2))
# for p >= 3275. log(2) > 2*(1/3 + (1/3)^3/3) = 56/81.
assert 2*(24*Fraction(56, 81))**2 > 540
assert Fraction(541, 540)**14 < c

limit = X + 4096
sieve = np.ones(limit+1, dtype=np.bool_)
sieve[:2] = False
sieve[4::2] = False
for p in range(3, isqrt(limit)+1, 2):
    if sieve[p]:
        sieve[p*p::2*p] = False
primes = np.flatnonzero(sieve).astype(np.int64)
nwin = int(np.searchsorted(primes, X))
assert nwin + 14 <= len(primes)
first, last = primes[:nwin], primes[14:14+nwin]
ratio_fails = 1000*last > 1027*first
todo = np.flatnonzero((first < L) | ratio_fails)
exceptional = []
for j in todo:
    P = tuple(map(int, primes[j:j+15]))
    if not uniform(P):
        exceptional.append(P)
print("windows with first prime below X:", nwin)
print("ratio failures with L <= first prime < X:", int(((first >= L) & ratio_fails).sum()))
print("windows failing uniform inequalities:", len(exceptional),
      "first/last initial prime:", (exceptional[0][0], exceptional[-1][0]), flush=True)

# For exceptional windows test EVERY eight-prime subset, hence every labeling.
# At each index use only necessary residue tests to discard nonsquares;
# decide every remaining term by integer square root.
mods = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
residues = {p: {r*r % p for r in range(p)} for p in mods}
interior = (1 << 54) - 2
hist, anchors = Counter(), Counter()
tested = candidates = 0
best = None
for P in exceptional:
    total = prod(P)
    q = 24*total
    tables = []
    for p in mods:
        d = q % p
        if d:
            R = residues[p]
            tables.append((p, [sum(1 << i for i in range(1,54) if (a+i*d) % p in R)
                               for a in range(p)]))
    for C in combinations(P, 8):
        D = prod(C)
        E = total//D
        x, y = 4*D-81*E, 4*D+81*E
        a = x*x
        assert y*y == a + 54*q
        mask = interior
        for p, table in tables:
            mask &= table[a % p]
            if not mask:
                break
        candidates += mask.bit_count()
        H = [0]
        while mask:
            bit = mask & -mask
            i = bit.bit_length()-1
            z = a + i*q
            if isqrt(z)**2 == z:
                H.append(i)
            mask ^= bit
        H.append(54)
        tested += 1
        hist[len(H)] += 1
        anchors[bool({1,2}.intersection(H)), bool({52,53}.intersection(H))] += 1
        if best is None or len(H) > len(best[-1]):
            best = (P, C, D, E, a, q, tuple(H))

benchmark = tuple(i for i in range(55) if isqrt(1+24*i)**2 == 1+24*i)
print("exceptional progressions tested:", tested, "interior isqrt checks:", candidates)
print("hit-count histogram:", sorted(hist.items()), "anchor histogram:", sorted(anchors.items()))
print("best (prime window, D primes, D, E, a, q, hit indices):", best)
print("benchmark:", benchmark, "count:", len(benchmark))
```
