```python
from fractions import Fraction
from math import factorial, comb, prod
from importlib.util import find_spec
from ctypes.util import find_library

print("arithmetic:", {p: bool(find_spec(p)) for p in ("flint", "gmpy2")},
      {p: find_library(p) for p in ("flint", "gmp")})

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

def rsk_row(n):
    row = [0]*(n+1)
    for lam in partitions(n,n):
        cols = [sum(a > j for a in lam) for j in range(lam[0])]
        hooks = prod(a-j+cols[j]-i-1
                     for i,a in enumerate(lam) for j in range(a))
        f, rem = divmod(factorial(n), hooks)
        assert not rem
        row[lam[0]] += f*f
    assert sum(row) == factorial(n) and sum(row[:3]) == comb(2*n,n)//(n+1)
    return row

N = 520
b = [0, Fraction(1)]
for j in range(1, N):
    b.append(b[j]*(N-j)/(j+1)**2)
L = [max(Fraction(2*j-1), Fraction((N+1)*j*j, N+j*j))
     for j in range(N+1)]
prev = rsk_row(17)
for m in range(18, 31):
    row = rsk_row(m)
    fail = None
    checked = 0
    for t in range(22, 2*m-3):
        suffix = Fraction()
        for k in range(t-1, 0, -1):
            i = t-k
            if i < m:
                suffix += b[k]*(prev[i]*L[k] - (row[i]-prev[i-1]))
            elif i == m:
                assert row[i]-prev[i-1] == 0
            checked += 1
            if suffix < 0 and fail is None:
                fail = (t,k,str(suffix))
    print(m, "suffixes", checked, "first failure", fail)
    prev = row
```
