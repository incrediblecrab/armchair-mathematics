```python
from math import comb, factorial
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left

N = 150
M = 2 * N
fac = [factorial(n) for n in range(M + 1)]
binoms = [[comb(n, i) for i in range(n + 1)] for n in range(M)]
sq = [[c*c for c in row] for row in binoms]
paired = [
    [(row[i] - (row[i-1] if i else 0))**2 for i in range(n//2 + 1)]
    for n, row in enumerate(binoms)
]

# Store A[n,k] = (n!)^2 [x^n]D_k. In this basis a product uses
# binom(n,i)^2. Pairing i with n+1-i in the Toda numerator gives
# (binom(n,i)-binom(n,i-1))^2 A[i,k] A[n+1-i,k].
prev = [1] + [0]*M
cur = [1]*(M + 1)
P = [[0]*(n + 2) for n in range(N + 1)]
for k in range(1, N + 1):
    for n in range(k, N + 1):
        P[n][k] = cur[n] - prev[n]
    if k == 2:
        assert all(a == comb(2*n, n)//(n+1) for n, a in enumerate(cur))
    if k == N:
        break
    nxt = []
    for n in range(len(cur) - 1):
        num = sum(w * cur[i] * cur[n+1-i] for i, w in enumerate(paired[n]))
        # Formal series division: the constant term of D_{k-1} is 1.
        div = sum(sq[n][i] * prev[i] * nxt[n-i] for i in range(1, n+1))
        nxt.append(num - div)
    prev, cur = cur, nxt

for n in range(1, N + 1):
    assert P[n][1] == P[n][n] == 1
    assert min(P[n][1:n+1]) > 0 and sum(P[n]) == fac[n]
    if n <= 8:
        direct = [0]*(n+2)
        for perm in permutations(range(n)):
            tails = []
            for v in perm:
                j = bisect_left(tails, v)
                if j == len(tails):
                    tails.append(v)
                else:
                    tails[j] = v
            direct[len(tails)] += 1
        assert P[n] == direct

ranked = {}
violations = []
signs = [0, 0, 0]  # negative, zero, positive
for n in range(3, N+1):
    row = P[n]
    ratios = []
    for k in range(2, n):
        den = row[k]**2
        gap = den - row[k-1]*row[k+1]
        signs[1 + (gap > 0) - (gap < 0)] += 1
        if gap < 0:
            violations.append((n, k))
        ratios.append((Fraction(gap, den), k))
    ranked[n] = sorted(ratios)

print("interior signs (negative, zero, positive):", signs)
print("negative pairs:", violations)
mins = {n: entries[0][0] for n, entries in ranked.items()}
for first in range(3, N+1, 20):
    last = min(N, first+19)
    print(f"n={first}..{last}, all minimizing k in order:",
          " ".join("/".join(str(k) for q,k in ranked[n] if q == mins[n])
                   for n in range(first, last+1)))
print("rows n>=4 where minimum did not strictly decrease:",
      [n for n in range(4, N+1) if mins[n] >= mins[n-1]])
best = min(mins.values())
for n in mins:
    if mins[n] == best:
        for q,k in ranked[n]:
            if q != best:
                break
            print("global closest (n,k):", (n,k))
            print("exact P[k-1], P[k], P[k+1]:", *P[n][k-1:k+2], sep="\n")
            print("minimum relative gap:", q)
for n in (3, 10, 25, 50, 75, 100, 125, 150):
    print("sample (n, k, floor(10^9 * minimum relative gap)):",
          n, ranked[n][0][1], (10**9 * mins[n]) // 1)
```
