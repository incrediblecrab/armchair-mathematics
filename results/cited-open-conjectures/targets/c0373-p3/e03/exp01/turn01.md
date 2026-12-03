```python
import ctypes.util
import importlib.util
import math
import pickle
import shutil
import tempfile
import time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="chen-growth-"))
print("work:", work, flush=True)
print("optional arithmetic:", {p: bool(importlib.util.find_spec(p)) for p in ("flint", "gmpy2", "numba")})
print("libraries:", {p: ctypes.util.find_library(p) for p in ("flint", "gmp", "gmpxx")})
print("compiler:", shutil.which("c++"), flush=True)

src = r'''
from math import comb, factorial

def rows_toda(N):
    # F_k(z) = sum u_k(m) z^m/(m!)^2. The radial Toda identity is
    # F_{k+1} F_{k-1} = F_k (z F_k')' - z (F_k')^2.
    M = 2*N
    C = [[comb(m,i)**2 for i in range(m+1)] for m in range(M+1)]
    W = [[comb(m,i)*(comb(m,i)-(comb(m,i-1) if i else 0))
          for i in range(m+1)] for m in range(M+1)]
    prev = [1]+[0]*M
    cur = [1]*(M+1)
    rows = [[0]*(n+2) for n in range(N+1)]
    for k in range(1,N+1):
        for n in range(k,N+1):
            rows[n][k] = cur[n]-prev[n]
        if k == N: break
        new = [1]
        for m in range(1,len(cur)-1):
            if m <= k+1:
                new.append(factorial(m))
                continue
            rhs = sum(w*cur[i]*cur[m+1-i] for i,w in enumerate(W[m]))
            rhs -= sum(C[m][i]*new[m-i]*prev[i] for i in range(1,m+1))
            new.append(rhs)
        prev,cur = cur,new
    for n in range(1,N+1):
        assert min(rows[n][1:-1]) > 0 and sum(rows[n]) == factorial(n)
    return rows

def step(a):
    return [0]+[v*v-l*r for l,v,r in zip(a,a[1:],a[2:])]+[0]

def protected(x,y):
    # x/y >= (3+sqrt(5))/2, also valid at padded endpoints.
    return x >= 2*y and (x-2*y)*(x-y) >= y*y

def scan_small(rows):
    best = None
    depth_counts = {}
    tested = 0
    misses = []
    milestones = []
    for n,a in enumerate(rows[1:],1):
        d = 0
        while True:
            assert min(a[1:-1]) > 0, ("nonpositive current entry",n,d)
            active = [k for k in range(2,n) if not protected(a[k]**2,a[k-1]*a[k+1])]
            if not active: break
            b = step(a)
            if min(b[1:-1]) <= 0:
                raise ArithmeticError(("nonpositive next entry",n,d+1,b))
            for k in active:
                nextgap = b[k]**2-b[k-1]*b[k+1]
                if nextgap <= 0:
                    raise ArithmeticError(("nonpositive two-step entry",n,k,d+2,nextgap))
                p = nextgap*a[k-1]*a[k+1]
                q = b[k-1]*b[k+1]*b[k]
                tested += 1
                if 2*p < 3*q:
                    misses.append((n,k,d))
                if best is None or p*best[1] < best[0]*q:
                    best = (p,q,n,k,d,tuple(a[k-2:k+3]))
            a = b
            d += 1
        depth_counts[d] = depth_counts.get(d,0)+1
        if n in (10,20,40,60,80) and best:
            milestones.append((n,best[2:5],10**9*best[0]//best[1]))
    return best,depth_counts,tested,misses,milestones
'''
(work/"baseline.py").write_text(src)
ns = {}
exec(src,ns)
t = time.monotonic()
rows = ns["rows_toda"](80)
assert rows[8][1:-1] == [1,1429,14337,17557,6105,841,49,1]
print("extracted through 80; seconds", round(time.monotonic()-t,2), flush=True)
res = ns["scan_small"](rows)
best, depths, tested, misses, milestones = res
p,q,n,k,d,local = best
g = math.gcd(p,q)
print("minimizer (n,k,depth):", (n,k,d), "five local entries:",local)
print("growth numerator, denominator:",p//g,q//g)
print("depth histogram:",depths,"site-steps:",tested,"below 3/2:",len(misses),misses[:8])
print("running minima (upper n, site, floor(10^9 growth)):",milestones)
with (work/"baseline.pickle").open("wb") as f:
    pickle.dump((rows,res),f)
print("total seconds:",round(time.monotonic()-t,2),flush=True)
```
