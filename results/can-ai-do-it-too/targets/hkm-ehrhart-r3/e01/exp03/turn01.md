```python
from fractions import Fraction
from itertools import accumulate
from math import comb, lcm, prod

LO, HI = 11, 48
S = (HI - 1) // 2 + 1  # includes one dilation not used for interpolation

# D[a][p][q]: append a zero, a positive coordinate, or a negative one.
D = [[[int(p == q == 0) for q in range(S + 1)] for p in range(S + 1)]]
for a in range(1, HI + 1):
    prev = D[-1]
    cols = [0] * (S + 1)
    table = []
    for row in prev:
        left = 0
        out = []
        for q, v in enumerate(row):
            out.append(v + left + cols[q])
            left += v
            cols[q] += v
        table.append(out)
    D.append(table)

def correction(n, a, limit):
    # A mass triple contributes to precisely the dilations M <= s < p+q.
    diff = [0] * (limit + 2)
    A, B = D[a], D[n - a]
    for M in range(1, limit + 1):
        for p in range(M // 2 + 1, M + 1):
            for q in range(M + 1 - p, p + 1):
                v = (1 if p == q else 2) * A[p][q] * B[M-p][M-q]
                diff[M] += v
                diff[min(p + q, limit + 1)] -= v
    return list(accumulate(diff[:-1]))

def interpolation(h, e):
    # H(s) = t^e P(t^2), t=2s+1. Return integer-scaled Lagrange weights.
    t = [2*s + 1 for s in range(h + 1)]
    x = [v*v for v in t]
    columns, denoms = [], []
    for i, xi in enumerate(x):
        poly = [1]
        for j, xj in enumerate(x):
            if j != i:
                poly = [u - xj*v for u, v in zip([0] + poly, poly + [0])]
        columns.append(poly)
        denoms.append(t[i]**e * prod(xi-xj for j, xj in enumerate(x) if j != i))
    scale = lcm(*map(abs, denoms))
    weights = [[columns[i][j] * (scale // denoms[i]) for i in range(h + 1)]
               for j in range(h + 1)]
    return scale, weights

def maximize(n, w):
    # Designate one largest part a and one strictly smaller part b.
    # Require a nonempty remainder; its parts may have any size <= a.
    dp = [None] * (n + 1)
    dp[0] = (0, ())
    optimum = None
    for a in range(1, n - 1):
        for t in range(a, n + 1):
            if dp[t-a] is not None:
                v = dp[t-a][0] + w[a]
                if dp[t] is None or v > dp[t][0]:
                    dp[t] = (v, dp[t-a][1] + (a,))
        for b in range(1, min(a - 1, n - a - 1) + 1):
            v, rest = dp[n-a-b]
            v += w[a] + w[b]
            if optimum is None or v > optimum[0]:
                optimum = (v, tuple(sorted((a, b) + rest, reverse=True)))
    return optimum

partitions = [1] + [0] * HI
for a in range(1, HI + 1):
    for n in range(a, HI + 1):
        partitions[n] += partitions[n-a]

signs = [0, 0, 0]  # negative, zero, positive coefficient minima
types = 0
first_negative = None
closest = None
for n in range(LO, HI + 1):
    d = n - 1
    h, e = divmod(d, 2)
    limit = h + 1
    base = list(accumulate(D[n][m][m] for m in range(limit + 1)))
    assert base == [sum(comb(d, j)**2 * comb(s+d-j, d)
                        for j in range(min(s, d) + 1)) for s in range(limit + 1)]
    samples = [base] + [correction(n, a, limit) for a in range(1, n - 1)]
    assert all(samples[a][1] == a*(a-1) for a in range(1, n - 1))

    scale, weights = interpolation(h, e)
    coefficients = [[sum(v*w for v, w in zip(row, W)) for W in weights]
                    for row in samples]
    t = 2*limit + 1
    assert all(sum(c*t**(2*j+e) for j, c in enumerate(C)) == scale*row[limit]
               for C, row in zip(coefficients, samples))

    types += partitions[n] - 1 - n//2 - sum(n % k == 0 for k in range(3, n+1))
    records = []
    for j in range(h + 1):
        power = 2*j + e
        w = [C[j] for C in coefficients]
        best, part = maximize(n, w)
        assert len(part) >= 3 and len(set(part)) >= 2 and sum(part) == n
        assert best == sum(w[a] for a in part) and w[0] > 0
        gap = w[0] - best
        signs[1 + (gap > 0) - (gap < 0)] += 1
        ratio = Fraction(gap, w[0])
        coefficient = Fraction(gap * 2**power, scale)
        record = (ratio, n, power, part, coefficient)
        records.append(record)
        if closest is None or ratio < closest[0]:
            closest = record
        if gap < 0 and first_negative is None:
            counts = [base[s] - sum(samples[a][s] for a in part)
                      for s in range(limit + 1)]
            first_negative = (n, power, part, coefficient, counts)
    if n in (11, 12, 23, 24, 35, 36, 47, 48):
        r = min(records)
        print(f"N={n}: lowest-power minimum/base={records[0][0]}; "
              f"worst minimum/base={r[0]}, exponent={r[2]}, type={r[3]}")

print("Eligible multipartitions:", types)
print("Coefficient minima (negative, zero, positive):", signs)
print("Smallest relative minimum (ratio, N, exponent, type, centered coefficient):", closest)
print("First negative (N, exponent, type, centered coefficient, H(0)..H(h+1)):",
      first_negative)
```
