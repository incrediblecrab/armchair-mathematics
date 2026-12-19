```python
from ctypes.util import find_library
from importlib.util import find_spec
from fractions import Fraction
from math import factorial, isqrt
from shutil import which

# F_w = exp(z) Q_w, sigma = -z Q'_w/Q_w.
# Seed and test the coefficient recurrence before choosing the arithmetic
# backend for the much larger paired rows.
def cumulative(n, w):
    s = [Fraction(0) for _ in range(n + 1)]
    f = [Fraction(1)]
    for d in range(1, n + 1):
        if d == w + 1:
            s[d] = Fraction(d, factorial(d)**2)
        elif d > w + 1:
            convolution = sum((6*i*(d-i) - 2*d)*s[i]*s[d-i]
                              for i in range(w + 1, d - w))
            s[d] = (convolution - (4*d - 6)*s[d-1]) / (d*((d-1)**2 - w*w))
        f.append((f[d-1] - sum(s[i]*f[d-i] for i in range(w+1, d+1))) / d)
    count = factorial(n)**2 * f[n]
    assert count.denominator == 1
    return count.numerator

# Compare with the defining permutation counts, not another series formula.
from itertools import permutations
from bisect import bisect_left
hist = [0]*9
for perm in permutations(range(8)):
    tails = []
    for x in perm:
        j = bisect_left(tails, x)
        if j == len(tails):
            tails.append(x)
        else:
            tails[j] = x
    hist[len(tails)] += 1
assert [cumulative(8, w) for w in range(1, 9)] == [sum(hist[:w+1]) for w in range(1, 9)]
print("recurrence check, n=8 exact masses:", hist[1:])

m = 4
for n in (m**6-1, m**6):
    k = isqrt(4*n) + 3*m
    print("target:", n, k, "cumulative widths:", list(range(k-2, k+2)),
          "count reconstruction bits:", factorial(n).bit_length())

print("modules:", {p: bool(find_spec(p)) for p in ("flint", "gmpy2", "numba", "Cython")})
print("libraries:", {p: find_library(p) for p in ("flint", "gmp", "mpfr")})
print("compiler:", which("c++"))
```
