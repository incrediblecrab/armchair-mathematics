```python
from math import factorial, prod
from functools import cache
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
import platform

print("machine", platform.machine(), "compiler", which("c++"))
print("libraries", {s: find_library(s) for s in ("flint", "gmp", "gmpxx", "ntl")})
print("modules", {s: bool(find_spec(s)) for s in ("flint", "gmpy2", "numba", "Cython")})

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + t for i in range(1, min(n, cap) + 1)
                 for t in parts(n-i, i))

def dimension(shape):
    # The factorial/Vandermonde form of the hook-length formula.
    h = tuple(a + len(shape)-1-i for i, a in enumerate(shape))
    v = prod(x-y for i, x in enumerate(h) for y in h[i+1:])
    f, rem = divmod(factorial(sum(shape))*v, prod(map(factorial, h)))
    assert rem == 0
    return f

def decade(a, b):
    # floor(log10(a/b)) using integers only.
    e = len(str(a))-len(str(b))
    return e - int(a*10**max(-e,0) < b*10**max(e,0))

import sys
sys.set_int_max_str_digits(0)
for m in range(7, 13):
    k, n = 14*m, 14*m*m-1
    B = sum(dimension((k-1,)*m+t)**2 for t in parts(m-1, k-1))
    print("A", m, n, k, "shapes", len(parts(m-1,k-1)),
          "floor(log10(B/n!))", decade(B, factorial(n)))
for m in range(16, 25):
    k, n = 2*m+1, 2*m*(m+1)
    w = [dimension((j,)*(n//j))**2 for j in (k-1,k+1)]
    print("B", m, n, k, "floor(log10(rectangle weight/n!))",
          [decade(v, factorial(n)) for v in w])
```
