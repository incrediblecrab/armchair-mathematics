```python
from math import comb, factorial
from decimal import Decimal, localcontext
from importlib.util import find_spec
from ctypes.util import find_library

m = 2  # m=1 gives k=2>n=1, outside the conjecture.
n, k = m**6, 2*m**3
N = n + k
B = [[comb(d, i)**2 for i in range(d + 1)] for d in range(N + 1)]
W = [[(comb(d, i) - (comb(d, i-1) if i else 0))**2
      for i in range(d//2 + 1)] for d in range(N + 1)]

# Entries are (d!)^2 [z^d] F_j. Radial Toda gives
# z F_{j-1} F_{j+1} = F_j (z*d/dz)^2 F_j - ((z*d/dz)F_j)^2.
prev = [1] + [0]*N
cur = [1]*(N + 1)
cumulative = {}
for j in range(1, k + 1):
    nxt = []
    for d in range(len(cur) - 1):
        rhs = sum(w*cur[i]*cur[d+1-i] for i, w in enumerate(W[d]))
        nxt.append(rhs - sum(B[d][i]*prev[i]*nxt[d-i] for i in range(1, d+1)))
    assert nxt[:j+2] == [factorial(d) for d in range(j+2)]
    if j+1 >= k-2:
        cumulative[j+1] = nxt[n]
    prev, cur = cur, nxt

a, b, c = [cumulative[j] - cumulative[j-1] for j in (k-1, k, k+1)]
assert 0 < a and 0 < b and 0 < c and cumulative[k+1] <= factorial(n)
D = b*b - a*c
print("m,n,k =", m,n,k)
print("P[k-1], P[k], P[k+1] =", a,b,c)
print("signed integer difference =", D)
with localcontext() as ctx:
    ctx.prec = 30
    print("m^2 C =", m*m*(Decimal(b*b)/Decimal(a*c)).ln())
print("larger-extraction backends:", {s: bool(find_spec(s)) for s in ("flint","gmpy2")}, 
      {s: find_library(s) for s in ("flint","gmp")})
```
