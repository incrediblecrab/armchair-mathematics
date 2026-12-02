```python
from functools import cache
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
import numpy as np

@cache
def C(n):
    f = [1]
    for h in range(1, n + 1):
        q = n + 1 - h
        f = ([h * f[0]]
             + [h * f[k] + q * f[k - 1] for k in range(1, len(f))]
             + [q * f[-1]])
    assert f[0] == factorial(n) and f == f[::-1] and sum(f) == (n + 1)**n
    return np.array(f, dtype=object)  # Python integers; convolution is exact

@cache
def large_product(ns):
    if len(ns) == 1:
        return C(ns[0])
    return np.convolve(large_product(ns[:-1]), C(ns[-1]))

perms = [(p, sum(p[i] > p[j] for j in range(4) for i in range(j)) % 2)
         for p in permutations(range(4))]
total_half = total_full = total_negative = total_zero = 0

for N in (16, 32, 64, 128, 256):
    for s in (0, 3):
        J = (s, N, N + 1, N + 2)
        D = s + 3*N + 9
        half = range(D // 2 + 1)
        sums = [np.zeros(D + 1, dtype=object) for _ in range(2)]
        at_one = [0, 0]
        for p, parity in perms:
            ns = tuple(j + i for j, i in zip(J, p))  # row p[c] in column c
            sums[parity] += np.convolve(C(ns[0]), large_product(tuple(sorted(ns[1:]))))
            at_one[parity] += prod((n + 1)**n for n in ns)
        E, O = sums
        assert all(np.array_equal(v, v[::-1]) and sum(v) == check
                   for v, check in zip(sums, at_one))
        c = E - O
        G = prod(factorial(j) for j in J)
        assert c[0] == 2 * G * prod(N + h - s for h in range(3))
        assert E[0] % G == O[0] % G == 0

        neg = [k for k in half if c[k] < 0]
        zeros = sum(c[k] == 0 for k in half)
        tight = min(half, key=lambda k: Fraction(c[k], E[k] + O[k]))
        margin = 10**15 * c[tight] // (E[tight] + O[tight])
        increasing = all(c[k-1] < c[k] for k in half if k)
        print(f"s={s} N={N} D={D} scanned={len(half)} negative={len(neg)} "
              f"zero={zeros} increasing_to_midpoint={increasing} "
              f"min_relative_margin_k={tight} floor_1e15_margin={margin}", flush=True)
        print(f"  k=0: even/G={E[0]//G} odd/G={O[0]//G}  (G=product of column factorials)")
        if (s, N) == (0, 16) or neg:
            k = neg[0] if neg else D // 2
            print(f"  certificate (s,N,k)=({s},{N},{k}) "
                  f"even={E[k]} odd={O[k]} difference={c[k]}", flush=True)

        total_half += len(half)
        total_full += D + 1
        total_negative += sum(x < 0 for x in c)
        total_zero += sum(x == 0 for x in c)
    large_product.cache_clear()

print(f"TOTAL: through_midpoint={total_half} full={total_full} "
      f"negative={total_negative} zero={total_zero}")
```
