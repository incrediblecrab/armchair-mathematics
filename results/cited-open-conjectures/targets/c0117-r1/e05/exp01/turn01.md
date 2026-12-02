```python
from math import comb, factorial
from bisect import bisect_left
from itertools import permutations
from time import monotonic
from tempfile import NamedTemporaryFile
from ctypes.util import find_library
from importlib.util import find_spec
import json

start = monotonic()
N = 257
fac = [factorial(s) for s in range(N + 1)]
U = [fac.copy() for _ in range(N + 1)]
U[0] = [1] + [0] * N
U[1] = [1] * (N + 1)

# Gessel's Toeplitz determinants satisfy
# F_(k-1) F_(k+1) = F_k (t F_k'' + F_k') - t (F_k')^2,
# where F_k(t) = sum_s U[k][s] t^s/(s!)^2.
# Isolate U[k][s+1] and pair indices i and s+1-i.
for s in range(2, N):
    c = [comb(s, i) for i in range(s + 1)]
    squares = [v*v for v in c]
    h = s // 2
    gaps = [(c[i] - c[i-1])**2 for i in range(1, h + 1)]
    for k in range(2, s + 1):
        lo, mid, hi = U[k-1:k+2]
        plus = sum(w*a*b for w, a, b in zip(squares, lo, hi[s::-1]))
        minus = sum(w*a*b for w, a, b in zip(gaps, mid[1:h+1], mid[s:s-h:-1]))
        mid[s+1] = plus - minus

P = [[1]] + [
    [0] + [U[k][s] - U[k-1][s] for k in range(1, s + 1)]
    for s in range(1, N + 1)
]
for s in range(1, N + 1):
    assert sum(P[s]) == fac[s] and min(P[s][1:]) > 0
    assert P[s][1] == P[s][-1] == 1
    assert U[2][s] == comb(2*s, s) // (s + 1)
    if s >= 2:
        assert P[s][-2] == (s-1)**2
for s in range(1, 9):
    direct = [0] * (s + 1)
    for perm in permutations(range(s)):
        tails = []
        for v in perm:
            i = bisect_left(tails, v)
            if i == len(tails):
                tails.append(v)
            else:
                tails[i] = v
        direct[len(tails)] += 1
    assert direct == P[s]

# Over all degrees, a=1 and a=n are both attained (decreasing
# and increasing permutations). Thus these cutoffs are sharp for
# the splitwise endpoint test, not necessarily for the conjecture.
for m in range(2, 33):
    prev = P[m-1] + [0]
    bounds = []
    for k in range(1, m + 1):
        p, q, r = prev[k], prev[k-1], P[m][k]
        for label, intercept, slope in (("a=1", p, q), ("a=n", q, p)):
            if slope:
                bounds.append(((r - intercept + slope - 1) // slope, k, label))
            else:
                assert intercept >= r
    cutoff = max(m, max(v for v, _, _ in bounds))
    print("m", m, "all-degree n >=", cutoff, "binding",
          [(k, label) for v, k, label in bounds if v == cutoff])

with NamedTemporaryFile(mode="w", dir=".", prefix="lis-exact-", suffix=".json",
                        delete=False) as f:
    json.dump(P, f, separators=(",", ":"))
    print("exact row cache:", f.name)
print("rows through", N, "seconds", round(monotonic()-start, 2),
      "gmpy2", find_spec("gmpy2") is not None, "libgmp", find_library("gmp"))
```
