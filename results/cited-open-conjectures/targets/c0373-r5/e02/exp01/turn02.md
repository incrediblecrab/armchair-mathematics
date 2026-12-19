```python
from itertools import groupby
from math import comb, factorial
from pathlib import Path

N = 324
path = Path("/home/runner/work/_temp/w/lis-toda-ux0kxjln.txt")
fac = [factorial(n) for n in range(N + 1)]

if path.is_file():
    with path.open() as f:
        rows = [None] + [list(map(int, line.split())) for line in f]
else:
    # Rebuild the same Toda coefficients if storage did not persist.
    U = [[1] + [0]*N] + [fac.copy() for _ in range(N)]
    for n in range(2, N + 1):
        m = n - 1
        c = [comb(m, i) for i in range(m + 1)]
        b = [v*v for v in c]
        d = [(c[i] - c[i-1])**2 for i in range(1, m//2 + 1)]
        for k in range(1, n):
            lo, a, hi = U[k-1:k+2]
            a[n] = (sum(w*x*y for w, x, y in zip(b, lo, hi[m::-1]))
                    - sum(w*x*y for w, x, y in zip(d, a[1:], a[m::-1])))
    rows = [None] + [[U[k][n] - U[k-1][n] for k in range(1, n+1)]
                     for n in range(1, N+1)]

assert len(rows) == N + 1
for n, row in enumerate(rows[1:], 1):
    assert len(row) == n and min(row) > 0 and sum(row) == fac[n]
    assert row[0] == row[-1] == 1
    if n >= 2:
        assert row[1] == comb(2*n, n)//(n+1) - 1
        assert row[-2] == (n-1)**2

def factor3(u, v, w):
    # Prove v² >= 3uw cheaply with integer bounds; decide exactly if inconclusive.
    eu, ev, ew = (max(0, x.bit_length() - 64) for x in (u, v, w))
    low = (v >> ev)**2
    high = 3*((u >> eu) + (eu != 0))*((w >> ew) + (ew != 0))
    shift = 2*ev - eu - ew
    if (low << max(shift, 0)) >= (high << max(-shift, 0)):
        return True
    return v*v >= 3*u*w

depths = {}
zero_entries = 0
for n in range(1, N):
    a = rows[n]
    j = 0
    while not all(factor3(u, v, w) for u, v, w in zip(a, a[1:], a[2:])):
        b = [v*v - u*w for u, v, w in zip([0] + a, a, a[1:] + [0])]
        j += 1
        negatives = [k for k, x in enumerate(b, 1) if x < 0]
        if negatives:
            print("NEGATIVE n,depth,sites:", n, j, negatives, flush=True)
            raise SystemExit
        zero_entries += b.count(0)
        a = b
    depths[n] = j

depths[N] = 6  # Certified by the complete-row check in turn 1.
print("certified_rows:", len(depths), "zero_support_entries_in_smaller_row_iterates:", zero_entries)
print("first factor-3 depth: inclusive n ranges")
for j, ns in groupby(range(1, N+1), key=depths.__getitem__):
    ns = list(ns)
    print(j, (ns[0], ns[-1]))
assert all(depths[n] == 4 for n in (51, 55, 60))
path.unlink(missing_ok=True)
```
