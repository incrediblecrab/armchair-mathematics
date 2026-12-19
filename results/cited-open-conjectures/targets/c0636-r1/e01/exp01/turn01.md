```python
from math import comb

n_lo, n_hi = 61, 400
cap = 100 * n_hi + 9  # L_4 - 1 at the largest n

def divide(x, d):
    for t in range(d, len(x)):
        x[t] += x[t - d]

def certificate(n, k, row):
    s0, s1, s2, s3 = row
    return (n, k, s0, s1, s2, s3), s0 + s2 - s1 - s3

h = [1] + [0] * cap  # after step d: product of 1/(1-q^j), 2 <= j <= d
series = [None] * 4
tested = zeros = negatives = 0
smallest = worst = None
first_bad = None

for d in range(2, 5 * n_hi + 1):
    divide(h, d)
    r = (-d) % 5
    m = d + r
    n = m // 5
    if n < n_lo or r > 3:
        continue

    L = [5 * m * j + comb(j + 1, 2) for j in range(5)]
    lo, hi = L[3], L[4] - 1
    x = h[:hi - L[r] + 1]
    if r == 0:
        for t in range(len(x) - 1, 0, -1):
            x[t] -= x[t - 1]
    else:
        for j in range(2, r + 1):
            divide(x, j)
    for j in (2 * m - 1, 3 * m - 1):
        divide(x, j)
    series[r] = x
    if r != 0:
        continue

    # Independent check against the defining product throughout the first chamber scanned.
    if n == n_lo:
        direct = [1, -2, 1] + [0] * (hi - 2)
        for j in range(1, m + 1):
            divide(direct, j)
            shift = 5 * m + j
            for t in range(hi, shift - 1, -1):
                direct[t] -= direct[t - shift]
        for j in (2 * m - 1, 3 * m - 1):
            divide(direct, j)

    local_worst = None
    for k in range(lo, hi + 1):
        row = tuple(series[j][k - L[j]] for j in range(4))
        pos, neg = row[0] + row[2], row[1] + row[3]
        coeff = pos - neg
        if n == n_lo:
            assert coeff == direct[k], (n, k)
        assert pos > 0 and neg > 0, (n, k, row)
        tested += 1
        zeros += coeff == 0
        negatives += coeff < 0
        if coeff < 0 and first_bad is None:
            first_bad = certificate(n, k, row)
        if smallest is None or coeff < smallest[1]:
            smallest = certificate(n, k, row)
        if local_worst is None or neg * local_worst[0] > pos * local_worst[1]:
            local_worst = (pos, neg, k, row)

    pos, neg, k, row = local_worst
    if worst is None or neg * worst[0] > pos * worst[1]:
        worst = (pos, neg, certificate(n, k, row))
    if n in (61, 100, 200, 400):
        print("n, k of strongest relative cancellation, floor(pos/neg):",
              n, k, pos // neg, flush=True)

assert tested == sum(25 * n + 4 for n in range(n_lo, n_hi + 1))
print("n range, coefficients checked, zeros, negatives:", n_lo, n_hi, tested, zeros, negatives)
print("minimum coefficient: (n,k,S0,S1,S2,S3), coefficient =", smallest)
print("strongest relative cancellation: (n,k,S0,S1,S2,S3), coefficient =", worst[2])
print("first counterexample:", first_bad)
```
