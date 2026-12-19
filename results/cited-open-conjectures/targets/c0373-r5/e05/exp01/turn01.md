```python
import ctypes.util
import importlib.util
import platform
import shutil
import sys
import time
from math import factorial

print("arithmetic backends:", {s: bool(importlib.util.find_spec(s)) for s in ("flint", "gmpy2", "numba", "Cython")})
print("native backends:", {s: ctypes.util.find_library(s) for s in ("flint", "gmp", "gmpxx", "ntl")})
print("compiler:", shutil.which("c++"), platform.machine(), sys.version.split()[0])

# Check the coefficient recurrence to be used for complete rows.
# D_k = exp(-t) F_k; [t^m]D_k = d[k,m]/(m!)^2.
# D_k (t D_k')' - t (D_k')^2 = D_{k-1}D_{k+1} - D_k^2.
from math import comb
N = 38
d = [[1]+[0]*N for _ in range(N+2)]
d[0] = [(-1)**m*factorial(m) for m in range(N+1)]
for m in range(1,N+1):
    for k in range(1,m):
        s = 0
        for i in range(m):
            h = m-1-i
            s += comb(m-1,i)**2*(d[k-1][i]*d[k+1][h]-d[k][i]*d[k][h])
        for i in range(1,m):
            h = m-i
            # (h^2-i*h) * binom(m,i)^2 / m^2
            c = (comb(m-1,i)-comb(m-1,i-1))*comb(m-1,i)
            s -= c*d[k][i]*d[k][h]
        d[k][m] = s

def complete(n):
    w = [comb(n,i)**2*factorial(n-i) for i in range(n+1)]
    return [sum(w[i]*(d[k][i]-d[k-1][i]) for i in range(n+1)) for k in range(1,n+1)]

assert complete(10) == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
p = complete(N)
assert sum(p) == factorial(N) and min(p)>0
j = 0
while any(3*v*v < 8*u*w for u,v,w in zip(p,p[1:],p[2:])):
    q = [0]+p+[0]
    b = [v*v-u*w for u,v,w in zip(q,q[1:],q[2:])]
    assert min(b)>0
    assert all(b[k]**2*p[k-1]*p[k+1] > p[k]**2*b[k-1]*b[k+1]
               for k in range(1,N-1) if 3*p[k]**2 < 8*p[k-1]*p[k+1])
    p=b
    j+=1
print("complete-row recurrence and strict-gain calibration:", N, "certification depth", j)
```
