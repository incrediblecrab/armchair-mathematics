```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import prevprime

N = 129
degree = 258
bound = factorial(N)
P = [[0] * (s + 1) for s in range(N + 1)]
P[0][0] = 1
M, p, prime_count = 1, 2**24, 0

while M <= bound:
    p = int(prevprime(p))
    assert p > degree and (degree + 1) * p**2 < 2**63 - p
    inv_M = pow(M, -1, p)
    f = 1
    f2 = [1]
    for s in range(1, degree + 1):
        f = f * s % p
        f2.append(f * f % p)
    prev = np.zeros(degree + 1, dtype=np.int64)
    prev[0] = 1
    cur = np.array([pow(v, -1, p) for v in f2], dtype=np.int64)
    scale = np.array(f2, dtype=np.int64)

    for k in range(1, N + 1):
        residues = ((cur[k:N+1] - prev[k:N+1]) * scale[k:N+1]) % p
        for s, residue in enumerate(residues, k):
            old = P[s][k]
            P[s][k] = old + M * (((int(residue) - old) * inv_M) % p)
        if k == N:
            break

        size = len(cur) - 1
        h = np.arange(1, size + 1, dtype=np.int64)
        deriv = h * cur[1:] % p
        radial = h * deriv % p
        num = np.convolve(cur, radial)[:size] % p
        num[1:] -= np.convolve(deriv, deriv)[:size-1] % p
        assert prev[0] == 1
        nxt = np.empty(size, dtype=np.int64)
        for s in range(size):
            dot = prev[1:s+1][::-1] @ nxt[:s]
            nxt[s] = (num[s] - dot) % p
        prev, cur = cur, nxt

    M *= p
    prime_count += 1

for s in range(1, N + 1):
    row = P[s]
    assert sum(row) == factorial(s) and min(row[1:]) > 0
    assert row[1] == row[s] == 1
    if s >= 2:
        assert row[2] == comb(2*s, s) // (s + 1) - 1
        assert row[s-1] == (s-1)**2
assert P[10][1:] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]

b = [row.index(max(row)) for row in P]
def coefficient(a, c, d):
    return sum(P[a][i] * P[c][d-i]
               for i in range(max(1, d-c), min(a, d-1) + 1))

ranked = []
patterns = Counter()
for m in range(48, 129):
    for n in range(m + 1, min(128, m + 4) + 1):
        pattern = (b[m] - b[m-1], b[n+1] - b[n])
        if pattern not in ((1, 0), (0, 1)):
            continue
        patterns[pattern] += 1
        threshold = Fraction(m, n+1)
        for j in range(-3, 4):
            d = b[m] + b[n] + j
            L = coefficient(m-1, n+1, d)
            R = coefficient(m, n, d)
            assert R > 0
            ratio = threshold * Fraction(L, R)
            gap = ratio - threshold
            assert (gap < 0) == (L < R)
            ranked.append((gap, m, n, d, j, ratio))
            if L < R:
                print("COUNTEREXAMPLE m n d left right:", m, n, d, L, R)

ranked.sort()
unit = 10**12
def floor12(f):
    return (unit * f.numerator) // f.denominator
def describe(item):
    gap, m, n, d, j, ratio = item
    return (m, n, d, j, floor12(gap), floor12(ratio - 1))

print("CRT primes, modulus bits, 129! bits:", prime_count, M.bit_length(), bound.bit_length())
print("mode at 47; changes (s,new mode):", b[47],
      [(s,b[s]) for s in range(48,130) if b[s] != b[s-1]])
print("pair counts by jump pattern:", sorted(patterns.items()))
print("tested, negative, zero, positive, normalized ratio below one:", len(ranked),
      sum(g < 0 for g,*_ in ranked), sum(g == 0 for g,*_ in ranked),
      sum(g > 0 for g,*_ in ranked), sum(item[5] < 1 for item in ranked))
print("m,n,d,j,floor(1e12*threshold gap),floor(1e12*(normalized ratio-1)):")
for item in ranked[:5]:
    print(describe(item))
print("smallest normalized ratio:", describe(min(ranked, key=lambda a: a[5])))
print("minimum threshold gap by n-m:",
      [(h, describe(next(a for a in ranked if a[2]-a[1] == h))) for h in range(1,5)])
```
