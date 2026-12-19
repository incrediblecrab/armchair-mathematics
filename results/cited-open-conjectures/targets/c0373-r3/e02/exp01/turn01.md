```python
from math import comb, factorial
from itertools import groupby
import sys

sys.set_int_max_str_digits(0)
N, lo = 144, 61
M = 2 * N
fac = [factorial(m) for m in range(M + 1)]

# Store F as f[m] = (m!)^2 [x^m]F. Product weights in this
# basis are binom(m,i)^2, and (xF')' shifts f by one place.
W, T = [], []
for m in range(M + 1):
    c = [comb(m, i) for i in range(m + 1)] + [0]
    W.append([v*v for v in c[:-1]])
    T.append([c[i] * (c[i] - c[i+1]) for i in range(m + 1)])

prev = [1] + [0] * M  # D_0
cur = [1] * (M + 1)   # D_1
rows = {n: [0] * (n + 2) for n in range(lo, N + 1)}

for k in range(1, N + 1):
    if k == 2:
        assert all(cur[n] == comb(2*n, n) // (n+1) for n in range(N+1))
    for n in range(max(lo, k), N + 1):
        rows[n][k] = cur[n] - prev[n]
    if k == N:
        break
    nxt = []
    for m in range(len(cur) - 1):
        # T combines the two Toda numerator terms multiplying
        # cur[i+1]*cur[m-i]. Divide by prev using prev[0] = 1.
        num = sum(t * cur[i+1] * cur[m-i] for i, t in enumerate(T[m]))
        known = sum(W[m][i] * prev[i] * nxt[m-i] for i in range(1, m+1))
        nxt.append(num - known)
    assert nxt[0] == 1
    prev, cur = cur, nxt

for n, a in rows.items():
    assert min(a[1:-1]) > 0 and sum(a) == fac[n], n
    assert a[1] == a[n] == 1 and a[n-1] == (n-1)**2, n
print("Exact row sums and endpoints verified:", lo, N)

depths = []
for n in range(lo, N + 1):
    a = rows[n]
    r = 0
    while True:
        certified = True
        b = [0]
        weakest = None
        for k in range(1, n + 1):
            A, B = a[k]**2, a[k-1]*a[k+1]
            b.append(A - B)
            s = 2*A - 3*B
            if s < 0 or s*s < 5*B*B:
                certified = False
            if n == N and B and (weakest is None or A*weakest[1] < B*weakest[0]):
                weakest = (A, B, k)
        if weakest:
            A, B, k = weakest
            print("n=144: depth, weakest k, floor(10^6 * square/neighbor product):",
                  r, k, 10**6*A//B)
        if certified:
            depths.append((n, r))
            break
        if min(b) < 0:
            k = next(i for i, v in enumerate(b) if v < 0)
            print("FAIL: n, k, first failing order:", n, k, r+1)
            print("Preceding triple:", *a[k-1:k+2], sep="\n")
            print("Negative entry:", b[k])
            break
        a = b + [0]
        r += 1
    if not certified:
        break

for r, group in groupby(depths, key=lambda pair: pair[1]):
    ns = [n for n, _ in group]
    print("Inclusive n range and first certification depth:", ns[0], ns[-1], r)
```
