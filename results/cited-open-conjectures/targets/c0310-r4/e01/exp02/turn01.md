```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod
import sys

sys.set_int_max_str_digits(0)
K = 8

@cache
def entry(n):
    # P_{n+1,1}(1,t) modulo t^9, in ascending degree.
    c = [1] + [0] * K
    for h in range(1, n + 1):
        for k in range(min(h, K), 0, -1):
            c[k] = h * c[k] + (n + 1 - h) * c[k - 1]
        c[0] *= h
    return tuple(c)

def minor(r, s):
    # dp[mask] uses the first popcount(mask) rows and the selected columns.
    dp = [[1] + [0] * K]
    for mask in range(1, 1 << r):
        i = mask.bit_count() - 1
        d = [0] * (K + 1)
        bits = mask
        while bits:
            bit = bits & -bits
            bits ^= bit
            j = bit.bit_length() - 1
            sign = -1 if (mask >> (j + 1)).bit_count() % 2 else 1
            p, q = dp[mask ^ bit], entry(s + i + j)
            for k in range(K + 1):
                d[k] += sign * sum(p[u] * q[k - u] for u in range(k + 1))
        dp.append(d)
    return dp[-1]

print("r s | signs(k=1..8) | constant/linear checks | min adjacent ratio (floor, k)")
for r in (4, 6, 8):
    for s in (32, 64, 128, 256):
        d = minor(r, s)
        constant = prod(factorial(j) * factorial(s + j) for j in range(r))
        H = sum(Fraction(1, h) for h in range(1, s + r + 1))
        linear = constant * (r * (s + r) * (H - 1) + comb(r, 2))
        signs = "".join("+" if v > 0 else "-" if v < 0 else "0" for v in d[1:])
        growth = None
        if all(v > 0 for v in d):
            ratio, k = min((Fraction(d[k], d[k-1]), k) for k in range(1, K + 1))
            growth = (ratio.numerator // ratio.denominator, k)
        print(r, s, signs, (d[0] == constant, d[1] == linear), growth, flush=True)
        if (r, s) == (4, 32):
            print("reference [t^2]D/D(0) =", Fraction(d[2], d[0]))
        for k in range(1, K + 1):
            if d[k] < 0:
                S = r * (s + r - 1)
                print("NEGATIVE: I =", tuple(range(r)), "J =", tuple(range(s, s + r)),
                      "(a exponent, b exponent) =", (S - k, k), "coefficient =", d[k])
```
