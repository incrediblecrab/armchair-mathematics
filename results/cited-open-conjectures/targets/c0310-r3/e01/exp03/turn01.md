```python
from fractions import Fraction
from math import comb, factorial
import sys

sys.set_int_max_str_digits(0)
K, R = 8, 10

def entry(n):
    f = [1] + [0] * K
    for h in range(1, n + 1):
        for k in range(min(h, K), 0, -1):
            f[k] = h * f[k] + (n + 1 - h) * f[k - 1]
        f[0] *= h
    return f

def bareiss_update(pivot, x, u, v, prev):
    q = []
    for k in range(K + 1):
        num = sum(pivot[h] * x[k-h] - u[h] * v[k-h] for h in range(k + 1))
        num -= sum(prev[h] * q[k-h] for h in range(1, k + 1))
        coeff, rem = divmod(num, prev[0])
        assert rem == 0, "Inexact Bareiss division"
        q.append(coeff)
    return q

print("d r D signs(k=1..8) floor(F8/F7) increasing(F0..F8)")
for d in (32, 64, 128, 256):
    entries = [entry(d + j) for j in range(2 * R - 1)]
    A = [[entries[i+j] for j in range(R)] for i in range(R)]
    prev = [1] + [0] * K
    expected_const = 1
    for p in range(R):
        r = p + 1
        pivot = A[p][p]
        expected_const *= factorial(p) * factorial(d + p)
        assert pivot[0] == expected_const
        if r in (4, 7, 10):
            m = d + r
            H = sum(Fraction(1, h) for h in range(1, m + 1))
            assert Fraction(pivot[1], pivot[0]) == r*m*(H - 1) + comb(r, 2)
            D = r * (d + r - 1)
            signs = ''.join('+' if c > 0 else '-' if c < 0 else '0' for c in pivot[1:])
            ratio = pivot[8] // pivot[7] if pivot[7] else "undefined"
            print(d, r, D, signs, ratio, all(x < y for x, y in zip(pivot, pivot[1:])), flush=True)
            if (d, r) == (32, 4):
                print("Exact F8/F0 at (32,4):", Fraction(pivot[8], pivot[0]))
            for k, c in enumerate(pivot[1:], 1):
                if c < 0:
                    print("WITNESS: I =", tuple(range(r)), "J =", tuple(range(d, d+r)),
                          "powers (a,b) =", (D-k, k), "coefficient =", c, flush=True)
        for i in range(p + 1, R):
            for j in range(i, R):
                A[i][j] = A[j][i] = bareiss_update(pivot, A[i][j], A[i][p], A[p][j], prev)
        prev = pivot
```
