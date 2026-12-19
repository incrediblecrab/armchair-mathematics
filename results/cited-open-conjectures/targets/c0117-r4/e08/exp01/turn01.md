```python
from math import factorial, comb
from fractions import Fraction
from importlib.util import find_spec
from ctypes.util import find_library

N = 42
h = [[0] * (N + 2) for _ in range(N + 1)]
h[0][0] = 1
dims = {(): 1}
for s in range(1, N + 1):
    nxt = {}
    for shape, f in dims.items():
        for r in range(len(shape) + 1):
            if r and r < len(shape) and shape[r - 1] == shape[r]:
                continue
            child = (shape + (1,) if r == len(shape) else
                     shape[:r] + (shape[r] + 1,) + shape[r + 1:])
            nxt[child] = nxt.get(child, 0) + f
    dims = nxt
    for shape, f in dims.items():
        h[s][shape[0]] += f * f
    assert sum(h[s]) == factorial(s)
    assert h[s][1] + h[s][2] == comb(2*s, s) // (s + 1)

def q(s, j):
    return h[s+1][j] - h[s][j-1]

stats = {}
failures = []
def record(kind, s, j, lhs, rhs):
    counts, ties = stats.setdefault(kind, ([0, 0, 0], []))
    sign = (lhs > rhs) - (lhs < rhs)
    counts[sign + 1] += 1
    if sign == 0 and len(ties) < 8:
        ties.append((s, j))
    if sign < 0:
        failures.append((s, j, kind, lhs, rhs))

for s in range(1, N):
    for j in range(1, s + 1):
        if s + 2 <= N:
            record("R_size", s, j, q(s+1,j)*h[s][j], q(s,j)*h[s+1][j])
        if j < s:
            record("R_width", s, j, q(s,j+1)*h[s][j], q(s,j)*h[s][j+1])
            record("TP2", s, j, h[s][j]*h[s+1][j+1], h[s][j+1]*h[s+1][j])

print("RSK rows through", N, "counts [negative, equal, positive]; sample ties:", stats)
print("first failures:", sorted(failures)[:3])
if failures:
    s, j, kind, _, _ = min(failures)
    n = s + 1
    for t in sorted({2*j, 2*j+1, 2*j+2}):
        pairs = []
        for i in range(1, (t//2) + 1):
            k = t-i
            if k > n:
                continue
            v = h[s][i]*q(n,k)-q(s,i)*h[n][k]
            if i != k:
                v += h[s][k]*q(n,i)-q(s,k)*h[n][i]
            pairs.append((i,k,v))
        A = sum(h[s][i]*h[n+1][t-i] for i in range(s+1) if 0 <= t-i <= n+1)
        B = sum(h[s+1][i]*h[n][t-i] for i in range(s+2) if 0 <= t-i <= n)
        assert A-B == sum(v for _,_,v in pairs)
        print("m,n,t:", s+1,n,t, "pair sums:", pairs, "A,B:", A,B)

print("arithmetic libraries:",
      {p: bool(find_spec(p)) for p in ("flint", "gmpy2")},
      "GMP:", find_library("gmp"), "FLINT:", find_library("flint"))
```
