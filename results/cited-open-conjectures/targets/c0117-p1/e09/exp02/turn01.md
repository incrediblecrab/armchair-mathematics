```python
from math import comb, factorial
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

print("Local table candidates:", [
    str(p) for p in Path(".").glob("*")
    if any(w in p.name.lower() for w in ("lis", "bornemann", "table", ".gz", ".zip", ".npy", ".npz"))
])
print("Arithmetic backends:", {m: find_spec(m) is not None for m in ("flint", "gmpy2")})
print("Libraries:", {m: find_library(m) for m in ("flint", "gmp", "gmpxx")})
print("Compiler:", which("g++") or which("clang++"))

def marked(n):
    return [comb(n, k)**2 * factorial(n-k) for k in range(n+1)]

def coeff(a, b, d):
    return sum(a[k]*b[d-k] for k in range(max(0, d+1-len(b)), min(d+1, len(a))))

for s in (300, 450, 600, 900):
    lo, mid, hi = map(marked, (s-1, s, s+1))
    for parity in (0, 1):
        best = None
        signs = [0, 0, 0]
        for d in range(s+2-parity, 3*s//2, 2):
            c0, c1 = coeff(mid, mid, d), coeff(lo, hi, d)
            signs[1+(c1>c0)-(c1<c0)] += 1
            if best is None or c1*best[1] < best[0]*c0:
                best = (c1, c0, d)
        c1, c0, d = best
        print("marked: s, parity, counts(-,0,+), argmin, floor(10^15*(min-1)):",
              s, parity, signs, d, 10**15*(c1-c0)//c0, flush=True)
```
