```python
from math import isqrt, prod
import numpy as np
from sympy import primerange

ks = range(6, 41)
P = 12_000
def pm(j): return j*(3*j-1)//2
def pp(j): return j*(3*j+1)//2
anchors = {k: (0, 1, 2, pm(k)) +
           tuple(i for j in range(k-3, k) for i in (pm(j), pp(j)))
           for k in ks}
forced = {k: [] for k in ks}

# Seek primes forcing p | q(q-24a) for every coprime pair passing
# the ten anchors. Their product gives an exact height exclusion.
for p in primerange(3, P+1):
    x = np.arange(p, dtype=np.int64)
    sq = np.zeros(p, dtype=bool)
    sq[x*x % p] = True
    # If p does not divide a=v^2, write r=q/a. An anchor i requires
    # 1+i*r to be a square mod p (zero included).
    common = x[(x != 0) & (x != 24 % p) &
               sq[(1+x) % p] & sq[(1+2*x) % p]]
    for k, A in anchors.items():
        # If p divides a, then q=w^2 mod p is a nonzero square.
        # Only use primes where some anchor rules out this case.
        if all(sq[i % p] for i in A):
            continue
        r = common
        for i in A[3:]:
            r = r[sq[(1+i*r) % p]]
            if not r.size:
                forced[k].append(p)
                break

print("k, N, forcing prime count, exact largest e with 24*10^(4e) <= product")
for k in ks:
    M = prod(forced[k])
    h = isqrt(isqrt(M//24))
    e = len(str(h))-1 if h else -1
    assert 24*10**(4*e) <= M < 24*10**(4*(e+1)) if e >= 0 else M < 24
    print(k, pp(k), len(forced[k]), e)
print("k=6 forcing primes:", forced[6])
print("k=6 exact product:", prod(forced[6]))
# For nonbenchmark pairs, 0 < |q(q-24a)| < 24*w^4, so divisibility
# by M excludes every w with 24*w^4 <= M without height enumeration.
```
