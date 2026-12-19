```python
from math import gcd, isqrt, prod
from sympy import primerange

primes = list(primerange(2, 200))
def least_block(p, lower):
    v = 16 if p == 2 else p
    while v < lower:
        v *= p
    return v

print("b p least_possible_c lower_q upper_Q survives")
for p in primes:
    b = p
    while b <= 54:
        # If the puncture is at 2, both root sums/differences are even,
        # so the denominator of 2uw/q loses at least three powers of 2.
        c = least_block(p, 8*b if p == 2 else b)
        others = sorted(least_block(t, c) for t in primes if t != p)
        low = c * prod(others[:13])
        high = 8 * 396**5 * b**6
        print(b, p, c, low, high, low <= high)
        b *= p
hits = [i for i in range(100) if isqrt(1+24*i)**2 == 1+24*i]
print("benchmark", len(hits), hits)
```
