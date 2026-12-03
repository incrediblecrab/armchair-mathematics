```python
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod
from shutil import which
from ctypes.util import find_library

g = 22
W = 3*g - 3
M = 5**57

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

def odd(a):
    return prod(range(1, 2*a + 2, 2))

# Count the target tuples independently of the intersection-number recurrence.
dp = [Counter() for _ in range(W + 1)]
dp[0][0, 0] = 1
for part in range(1, W + 1):
    v = v5(odd(part + 1))
    for w in range(part, W + 1):
        for (n, e), count in dp[w-part].items():
            dp[w][n+1, e+v] += count

H = 24**g * factorial(g)
by_length = Counter()
by_k = Counter()
for (n, e), count in dp[W].items():
    if n % 5 == 2:
        by_length[n] += count
        by_k[e + v5(H) - 11] += count
print("Target counts by length:", sorted(by_length.items()))
print("Total targets:", sum(by_k.values()), "k range:", (min(by_k), max(by_k)),
      "automatic passes (k<=0):", sum(c for k,c in by_k.items() if k <= 0))
assert max(by_k) < 57

# Independent exact certificate for the entire first target length.
# Dijkgraaf's two-point function: homogeneous genus-g part of (1+x)F(x,1).
b = [Fraction(0) for _ in range(3*g + 1)]
for j in range(g + 1):
    m = g-j
    den = 24**m * factorial(m) * 4**j * odd(j)
    for i in range(m + 1):
        for t in range(j + 1):
            b[3*i + j + t] += Fraction(comb(m,i)*comb(j,t), den)
f = []
for c in b[:-1]:
    f.append(c - (f[-1] if f else 0))
assert f[-1] == b[-1] and f == f[::-1] and f[0] == Fraction(1,H)

hist = Counter()
best = None
for a in range(2, (3*g-1)//2 + 1):
    d = 3*g-1-a
    I = f[a]
    C = H * odd(a) * odd(d)
    N = C*I
    assert N.denominator == 1
    k = v5(C)-11
    excess = k > 0 and (N.numerator % M) % 5**k != 0
    e = v5(I.denominator)
    assert excess == (e >= 12)
    hist[e] += 1
    if best is None or e > best[0]:
        best = (e, (a,d), I)
assert sum(hist.values()) == by_length[2]
print("Two-mark denominator exponents:", sorted(hist.items()))
print("Two-mark maximum, tuple, exact integral:", *best)

p = [sum(row.values()) for row in dp]
print("Ordered multiset split products for the genus-22 tau_2 pivot:",
      sum(p[3*h-2]*p[3*(g-h)-2] for h in range(1,g)))
print("Compiled arithmetic available:", which("g++") or which("clang++"),
      "GMP:", find_library("gmp"))
```
