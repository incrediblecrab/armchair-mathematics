```python
import math, sys, time, shutil, importlib.util, ctypes.util
from fractions import Fraction

print("accelerators:", {p: bool(importlib.util.find_spec(p)) for p in ("gmpy2", "flint", "numba")},
      "libraries:", {p: ctypes.util.find_library(p) for p in ("gmp", "flint")},
      "c++:", shutil.which("c++"), flush=True)
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def near(t):
    c = next(i for i in range(1, t + 1) if i**3 >= t)
    return [(t*t + 2*t-a, t*t + 2*t+a, 4*t) for a in range(2*c+1)]

groups = {t: near(t) for t in range(16, 21)}
tests = sum(groups.values(), [])
wanted = {s for m,n,d in tests for s in (m-1,m,n,n+1)}
K = max(d-1 for m,n,d in tests)
N = max(wanted)
L = N+K-1
start = time.monotonic()
fac = [Z(math.factorial(s)) for s in range(L+1)]
sq, delta = [], []
for s in range(L+1):
    b = [Z(1)]
    for i in range(1, s+1):
        b.append(b[-1]*(s+1-i)//i)
    sq.append([v*v for v in b])
    delta.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(s//2+1)])

old = [Z(s == 0) for s in range(L+1)]
cur = [Z(1)]*(L+1)
rows = {s:[0,1] for s in wanted}
for k in range(1,K):
    new = fac[:k+2]
    for s in range(k+2,L-k+1):
        # Symmetrized coefficient of F_k (z F'_k)' - z (F'_k)^2,
        # multiplied by (s!)^2. The unpaired middle term is zero.
        v = sum(w*cur[i]*cur[s+1-i] for i,w in enumerate(delta[s]))
        if k > 1:
            v -= sum(sq[s][i]*old[i]*new[s-i] for i in range(1,s+1))
        assert fac[s] >= v >= cur[s]
        new.append(v)
    for s in wanted:
        rows[s].append(new[s]-cur[s])
    if k == 1:
        assert all(new[s] == math.comb(2*s,s)//(s+1) for s in range(len(new)))
    old,cur = cur,new

def coeff(s,t,d):
    return sum(rows[s][i]*rows[t][d-i] for i in range(1,d))

for t, group in groups.items():
    margins = []
    for m,n,d in group:
        A,B = coeff(m-1,n+1,d),coeff(m,n,d)
        if A < B:
            print("WITNESS",m,n,d,"A",hex(A),"B",hex(B),flush=True)
        margins.append(Fraction(int(A-B),int(B)))
    j = min(range(len(group)), key=margins.__getitem__)
    print("t",t,"positive",sum(x>0 for x in margins),"of",len(group),
          "argmin",group[j],"floor(10^9 D/B)",10**9*margins[j]//1,
          "strictly increases with gap",all(x<y for x,y in zip(margins,margins[1:])),
          flush=True)
print("elapsed", round(time.monotonic()-start,2),flush=True)
```
