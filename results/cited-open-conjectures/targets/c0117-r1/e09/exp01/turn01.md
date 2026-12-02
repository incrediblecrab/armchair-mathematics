```python
from math import comb, factorial
from bisect import bisect_left
from itertools import permutations
from importlib.util import find_spec
from ctypes.util import find_library
from pathlib import Path
import tempfile, json, time

start = time.monotonic()
N = 257
fac = [factorial(i) for i in range(N + 1)]
# u[k][r] counts r-permutations with LIS <= k.
u = [fac[:k+1] + [0]*(N-k) for k in range(N+1)]
u[1] = [1]*(N+1)
# Coefficient recurrence from the two-time Toda identity for Gessel's
# determinant: F_{k-1} F_{k+1} = F_k (t F_k')' - t (F_k')^2.
for r in range(1, N):
    b = [comb(r, i) for i in range(r+1)]
    w = [v*v for v in b]
    v = [(b[i]-b[i-1])**2 for i in range(1, (r+2)//2)]
    for k in range(2, r+1):
        a, c, e = u[k-1], u[k], u[k+1]
        rhs = sum(q*e[i]*a[r-i] for i,q in enumerate(w))
        known = sum(q*c[i]*c[r+1-i] for i,q in enumerate(v, 1))
        c[r+1] = rhs - known

P = [[1]] + [[0] + [u[k][r]-u[k-1][r] for k in range(1,r+1)]
               for r in range(1,N+1)]
for r in range(2,N+1):
    assert sum(P[r]) == fac[r] and min(P[r][1:]) > 0
    assert u[2][r] == comb(2*r,r)//(r+1)
    assert P[r][-2:] == [(r-1)**2, 1]
for r in range(1,9):
    direct = [0]*(r+1)
    for perm in permutations(range(r)):
        tails = []
        for x in perm:
            i = bisect_left(tails,x)
            if i == len(tails): tails.append(x)
            else: tails[i] = x
        direct[len(tails)] += 1
    assert direct == P[r]

B = []
for r in range(N):
    row, acc = [], 0
    for i,p in enumerate(P[r]):
        acc += (r+1)*p-P[r+1][i]
        row.append(acc)
    assert row[-1] == P[r+1][-1] and min(row) >= 0
    B.append(row)
assert B[0] == P[0] == [1]

def coeff(a,b,d):
    return sum(a[i]*b[d-i] for i in range(max(0,d-len(b)+1),min(d+1,len(a))))

neg = [0,0]
zero = [0,0]
checked = 0
examples = []
for n in range(1,41):
    for s in range(n):
        for d in range(s+n+1):
            c = coeff(P[s],B[n],d)-coeff(B[s],P[n],d)
            h = (n-s)*coeff(P[s],P[n],d)-c
            for j,z in enumerate((c,h)):
                neg[j] += z < 0
                zero[j] += z == 0
            checked += 1
            if min(c,h)<0 and len(examples)<6:
                D = [coeff(P[s],P[n+1],i)-coeff(P[s+1],P[n],i) for i in (d,d+1)]
                examples.append((s,n,d,c,h,*D))

path = Path(tempfile.mkdtemp(prefix="lis-slot-"))/"rows.json"
path.write_text(json.dumps(P,separators=(",",":")))
print("Exact rows saved:", path, "last row:", N, "seconds:", round(time.monotonic()-start,2))
print("n<=40 degrees checked:",checked,"negative (C,H):",neg,"zero:",zero)
print("First failures (s,n,d,C_d,H_d,D_d,D_{d+1}):",examples)
print("Acceleration:", {m:bool(find_spec(m)) for m in ("gmpy2","flint")}, 
      {m:find_library(m) for m in ("gmp","flint")})
```
