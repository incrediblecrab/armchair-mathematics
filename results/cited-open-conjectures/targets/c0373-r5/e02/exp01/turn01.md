```python
from math import comb, factorial
from tempfile import NamedTemporaryFile
from time import monotonic

N = 324
start = monotonic()
fac = [factorial(n) for n in range(N + 1)]

# U[k][n] = (n!)^2 [t^n] F_k. For n <= k this is n!.
U = [[1] + [0] * N] + [fac.copy() for _ in range(N)]
for n in range(2, N + 1):
    m = n - 1
    c = [comb(m, i) for i in range(m + 1)]
    b = [v*v for v in c]
    d = [(c[i] - c[i-1])**2 for i in range(1, m//2 + 1)]
    for k in range(1, n):
        lo, a, hi = U[k-1], U[k], U[k+1]
        # F_{k-1} F_{k+1} = F_k (t F'_k)' - t (F'_k)^2.
        # Pairing i and n-i on the RHS gives the squared differences d.
        a[n] = (sum(w*x*y for w, x, y in zip(b, lo, hi[m::-1]))
                - sum(w*x*y for w, x, y in zip(d, a[1:], a[m::-1])))
    assert U[1][n] == 1 and U[2][n] == comb(2*n, n)//(n+1)
    assert U[n-1][n] == fac[n] - 1

rows = [None] + [[U[k][n] - U[k-1][n] for k in range(1, n+1)]
                 for n in range(1, N+1)]
for n in range(1, N+1):
    assert min(rows[n]) > 0 and sum(rows[n]) == fac[n]
assert rows[4] == [1, 13, 9, 1]
assert rows[N][-2] == (N-1)**2

# Preserve the lower-degree extraction for the subsequent row screen.
with NamedTemporaryFile(mode="w", prefix="lis-toda-", suffix=".txt",
                        dir=".", delete=False) as f:
    for row in rows[1:]:
        print(*row, file=f)
    print("row_file:", f.name, flush=True)
print("extraction_seconds:", round(monotonic()-start, 2),
      "sum(row324) == 324!:", sum(rows[N]) == fac[N], flush=True)

a = [0, *rows[N], 0]
expected = [68159, 129090, 239538, 420420, 663525, 886685]
j = 0
while True:
    sq = [x*x for x in a[1:-1]]
    cross = [x*y for x, y in zip(a, a[2:])]
    bad = [k for k, (s, p) in enumerate(zip(sq, cross), 1) if s < 3*p]
    ratio, site = min((10**6*sq[k-1]//cross[k-1], k)
                      for k in range(2, N))
    print("depth", j, "factor3_violations", len(bad),
          "min_ratio_floor_1e6", ratio, "at_k", site, flush=True)
    b = [s-p for s, p in zip(sq, cross)]
    if j < 6:
        margin = 10**6*b[44]//sq[44]
        print("k45_margin_floor_1e6", j+1, margin, flush=True)
        assert margin == expected[j]
    if min(b) < 0:
        k = b.index(min(b)) + 1
        print("NEGATIVE n,k,depth:", N, k, j+1, flush=True)
        break
    if not bad and j >= 5:
        print("CERTIFIED n,depth:", N, j, flush=True)
        break
    a = [0, *b, 0]
    j += 1
```
