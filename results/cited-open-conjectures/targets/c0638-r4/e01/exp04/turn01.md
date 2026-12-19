```python
from math import comb, factorial
from fractions import Fraction
from decimal import Decimal, getcontext
from importlib.util import find_spec
from shutil import which

def drift_offset(m):
    u = Fraction(m - 1, m + 1)
    lo = 2 * sum(u**(2*i + 1) / (2*i + 1) for i in range(32))
    hi = lo + 2*u**65 / (65*(1-u*u))
    # d = floor(m*s) iff 16*d^3 <= 9*m^3*log(m)^2 < 16*(d+1)^3.
    d = 0
    while 16*(d+1)**3 <= 9*m**3*lo**2:
        d += 1
    assert 9*m**3*hi**2 < 16*(d+1)**3
    return d

def integer_toda(n, k):
    N = n + k
    prev = [1] + [0]*N
    cur = [1]*(N+1)  # cur[d] = (d!)^2 [z^d] F_1
    counts = {}
    for j in range(1, k+1):
        nxt = []
        for d in range(len(cur)-1):
            # Pair b,c with b+c=d+1 in the radial Toda numerator.
            rhs = sum((comb(d,b) - (comb(d,b-1) if b else 0))**2
                      * cur[b]*cur[d+1-b] for b in range((d+2)//2))
            rhs -= sum(comb(d,b)**2 * prev[b]*nxt[d-b]
                       for b in range(1,d+1))
            nxt.append(rhs)
        assert nxt[0] == 1
        if j+1 in (k-1, k, k+1):
            counts[j+1] = nxt[n] - cur[n]
        prev, cur = cur, nxt
    return tuple(counts[i] for i in (k-1,k,k+1))

m = 2
n, k = m**6, 2*m**3 + drift_offset(m)
a,b,c = integer_toda(n,k)
D = b*b-a*c
assert 0 < min(a,b,c) and a+b+c <= factorial(n)
getcontext().prec = 40
s = (Decimal(3)*Decimal(m).ln()/4)**(Decimal(2)/3)
C = (Decimal(b*b)/Decimal(a*c)).ln()
print("m,n,k =", m,n,k, "\nP[k-1],P[k],P[k+1] =", a,b,c,
      "\nD =", D, "\nC =", C, "\nm^2 sqrt(s) C =", m*m*s.sqrt()*C, flush=True)
print("Larger-run backends:", {x:find_spec(x) is not None
                               for x in ("flint","gmpy2","numba")},
      "C++:", which("c++"))
```
