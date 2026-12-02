```python
from math import factorial
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
from time import monotonic

print("arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint","gmpy2","numba")},
      {s: find_library(s) for s in ("flint","gmp","gmpxx")},
      "compilers:", [s for s in ("gcc","g++","clang") if which(s)], flush=True)

S = 1 << 256
D = 10**15
def ceildiv(a,b):
    return -(-a//b)

for n in (1281,1282,1568):
    start = monotonic()
    B = [factorial(n)]
    for s in range(n):
        B.append(B[-1]*(n-s)//(s+1)**2)
    lo, hi = {}, {}
    for k in range(n,80,-1):
        term = A = B[k]
        for s in range(k,n):
            h = s-k
            term = term*((2*s+1)*(2*s)*(n-s))//((h+1)*(2*s-h)*(s+1)**2)
            A += -term if h%2 == 0 else term
        b = 2*k+2
        err = B[b] << (2*b) if b <= n else 0
        if A <= 0 or (err << 220) > A:
            break
        lo[k], hi[k] = A-err, A
    first = min(lo)
    print("n", n, "certified occupation inputs", (first,n), "seconds", round(monotonic()-start,2), flush=True)
    lo[n+1] = hi[n+1] = 0
    ql = {k:S*lo[k-1]*lo[k+1]//hi[k]**2 for k in range(first+1,n+1)}
    qu = {k:ceildiv(S*hi[k-1]*hi[k+1],lo[k]**2) for k in ql}
    for j in range(10):
        left = min(ql)
        i = max(ql,key=ql.get)
        m = max(qu.values())
        print(j, "k-range", (left,n), "max times 10^15 in",
              (D*ql[i]//S,ceildiv(D*m,S)), "possible maximizers",
              [k for k in qu if qu[k]>=ql[i]], "above barrier",
              sum(8*v>3*S for v in ql.values()), sum(8*v>3*S for v in qu.values()), flush=True)
        assert m < S
        if j == 9 or 8*m <= 3*S:
            break
        l,u = {n:0},{n:0}
        for k in range(left+1,n):
            l[k] = ql[k]**2*(S-qu[k-1])*(S-qu[k+1])//(S*(S-ql[k])**2)
            u[k] = ceildiv(qu[k]**2*(S-ql[k-1])*(S-ql[k+1]),S*(S-qu[k])**2)
        ql,qu = l,u
```

