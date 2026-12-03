```python
from math import comb, factorial
from decimal import Decimal, localcontext
from importlib.util import find_spec
from ctypes.util import find_library

def toda_integer(n, k):
    # F_j[h] is stored as (h!)^2 [z^h] F_j.
    d = n + k
    prev, cur = [1] + [0]*d, [1]*(d+1)
    weights = []
    for h in range(d):
        b = [comb(h, i) for i in range(h+1)]
        w = [(b[i] - (b[i-1] if i else 0))**2 for i in range(h//2+1)]
        weights.append((w, [v*v for v in b]))
    masses = {}
    for j in range(1, k+1):
        nxt = []
        for h in range(len(cur)-1):
            w, b2 = weights[h]
            numerator = sum(v*cur[i]*cur[h+1-i] for i,v in enumerate(w))
            nxt.append(numerator - sum(b2[i]*prev[i]*nxt[h-i] for i in range(1,h+1)))
        assert nxt[0] == 1
        masses[j+1] = nxt[n] - cur[n]
        prev, cur = cur, nxt
    return tuple(masses[j] for j in (k-1,k,k+1))

def one_particle(n, j):
    # (3.13): expand the defining polynomial for U_{n-j}(n).
    t = comb(n,j)**2 * factorial(n-j)
    total = t
    for h in range(j,n):
        num = -t*(n-h)*(2*h)*(2*h+1)
        den = (h+1)**2*(h+1-j)*(h+j)
        t, rem = divmod(num,den)
        assert not rem
        total += t
    return total

def stats(m, label, triple):
    l,c,r = triple
    assert min(triple) > 0
    d = c*c - l*r
    with localcontext() as ctx:
        ctx.prec = 32
        curvature = m*m*(Decimal(c*c)/Decimal(l*r)).ln()
    print(label, "minor sign", (d>0)-(d<0),
          "floor(10^15 R)", 10**15*c*c//(l*r),
          "m^2 log R", curvature, flush=True)

# -2.339 < a < -2.338, giving floors -5, -8, -10 respectively.
for m, shift in [(2,-5),(3,-8),(4,-10)]:
    n,k = m**6, 2*m**3+shift
    print("m,n,k =", m,n,k, flush=True)
    U = tuple(one_particle(n,j) for j in (k-1,k,k+1))
    stats(m,"one-particle U",U)
    if m == 2:
        P = toda_integer(n,k)
        print("P triple", P)
        print("P minor", P[1]**2-P[0]*P[2])
        assert all(0 < p <= u <= factorial(n) for p,u in zip(P,U))
        stats(m,"exact LIS P",P)
print("available accelerators:",
      {p:bool(find_spec(p)) for p in ("flint","gmpy2","numba")},
      {p:find_library(p) for p in ("flint","gmp")})
```
