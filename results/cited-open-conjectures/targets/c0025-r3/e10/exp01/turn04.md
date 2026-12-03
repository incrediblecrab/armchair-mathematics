```python
from fractions import Fraction as F
from math import factorial, isqrt
from collections import Counter

primes = [p for p in range(3, 500, 2)
          if all(p % j for j in range(2, isqrt(p) + 1))]

def medium_bound(n):
    P = [p for p in primes if p*p > n and 2*p + 2 <= n]
    S = sum((F(1, p) for p in P), F(0))
    collision = F(0)
    for p in P:
        for k in range(1, n//p):
            left = n - (k+1)*p
            # Ordered, distinct marked cycles of lengths p and kp.
            # With fewer than two spare letters, only an odd k gives even sign.
            weight = 1 if left >= 2 else 2*(k % 2)
            collision += F(weight, k*p*p)
    return S - S*S/2 - collision

v, n = min((medium_bound(n), n) for n in range(196, 1000))
print("Parity-refined Bonferroni minimum on [196,999]:", n, v)
print("Certified lower bound rounded down to thousandths:", int(1000*v), "/ 1000")
print("Exceeds the exact n=12 sieve mass:", v > F(12029,42525))

def parts(n, top):
    if n == 0:
        yield ()
    for j in range(min(n, top), 0, -1):
        for rest in parts(n-j, j):
            yield (j,) + rest

bins = Counter()
for t in parts(12, 12):
    if (12-len(t)) % 2:
        continue
    z = 1
    for j,m in Counter(t).items():
        z *= j**m * factorial(m)
    witnesses = tuple(p for p in (3,5,7) if p in t and sum(j%p == 0 for j in t) == 1)
    bins[witnesses] += factorial(12)//z
size = sum(bins.values())
good = size - bins[()]
assert size == factorial(12)//2 and F(good,size) == F(12029,42525)
print("A_12 elements by exact set of isolatable eligible primes:", sorted(bins.items()))
print("A_12 qualified / total:", good, "/", size)
```
