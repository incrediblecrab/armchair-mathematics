```python
from math import comb, factorial, isqrt
from fractions import Fraction
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
import time

def one_counts(n, ks):
    # (n!)^2 [t^n] exp(t) K_{k-1,k-1}(t).
    out = {}
    for k in ks:
        term = comb(2*n-1, n-k)
        total = term
        for m in range(n, k, -1):
            num = term*m*m*(m-k)*(m+k-1)
            den = (n-m+1)*(2*m-1)*(2*m-2)
            term, rem = divmod(num, den)
            assert rem == 0
            total = term-total
        out[k] = total
    return out

assert one_counts(6,[1,2,3,4,5,6])[2] == 156
for n in (1024,2048):
    a,b = isqrt(4*n-1)+1,isqrt(15*n)+1
    t=time.monotonic()
    u=one_counts(n,range(a-1,b+2))
    margins=[(1-Fraction(u[k-1]*u[k+1],u[k]**2),k) for k in range(a,b+1)]
    v,k=min(margins)
    print("one-site only", n, a,b, "minimum at",k, "floor(10^24 margin)",10**24*v.numerator//v.denominator, "seconds",round(time.monotonic()-t,2),flush=True)
print("exact arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint","gmpy2","numba")}, {s:find_library(s) for s in ("gmp","flint","ntl")}, "C++:",which("g++"))
```
