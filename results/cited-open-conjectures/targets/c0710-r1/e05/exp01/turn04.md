```python
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt
import numpy as np
from sympy import factorint, primerange

def small_max(q):
    classes = defaultdict(list)
    for x in range(isqrt(q*q + 56*q) + 1):
        if gcd(x, q) == 1:
            classes[x*x % q].append(x)
    best = (0, 0)
    for xs in classes.values():
        for j, x in enumerate(xs):
            if x > q:
                break
            n = bisect_right(xs, isqrt(x*x + 56*q)) - j
            best = max(best, (n, -x))
    return best[0], -best[1]

small = {q: small_max(q) for q in range(1, 641)}
m = max(n for n, x in small.values())
print("q<=640: max57 and all attaining (q,first root):",
      m, [(q,x) for q,(n,x) in small.items() if n == m])
print("77-family small exceptions (q,max57,first root):",
      [(q,*small[q]) for q in (308,462)])

# Apply the same seven-root divisor filter to every cofactor B<=100000.
# R(q)=2R(B) when z is an odd prime power exactly dividing q=B*z.
limit = 100000
zbound = (56*limit-1)//36  # seven different integers have diameter >=6
pp = []
for p in primerange(3, zbound+1):
    z = p
    while z <= zbound:
        pp.append(z)
        z *= p
pp.sort()

counts = [0,0,0]
over100k, remaining = set(), set()
maxq = maxratio = None
for B in range(1, limit+1):
    fs = factorint(B)
    r = 1
    for p,e in fs.items():
        r *= 2 if p != 2 else 1 << min(e-1,2)
    if r < 16:
        continue
    counts[0] += 1
    unit = np.ones(B, dtype=np.bool_)
    for p in fs:
        unit[::p] = False
    xs = np.flatnonzero(unit).astype(np.int64)
    sq = xs*xs % B
    order = np.argsort(sq, kind="stable")
    roots = xs[order].reshape(-1,r)
    residues = sq[order].reshape(-1,r)
    assert np.all(residues[:,0] == residues[:,-1])
    d = int(min(np.min(roots[:,6:] - roots[:,:-6]),
                np.min(B + roots[:,:6] - roots[:,-6:])))
    zmax = (56*B-1)//(d*d)
    zs = [z for z in pp[:bisect_right(pp,zmax)] if gcd(z,B) == 1]
    if not zs:
        continue
    counts[1] += 1
    counts[2] += len(zs)
    q = B*zs[-1]
    info = (q,B,zs[-1],r,d)
    maxq = max(maxq,info) if maxq else info
    row = (Fraction(q,(2*r)**2),info)
    maxratio = max(maxratio,row) if maxratio else row
    for z in zs:
        q = B*z
        if q > 100000:
            over100k.add(q)
            if q > 512*(2*r)**2:
                remaining.add(q)
print("B<=100000: counts (R(B)>=16, with any surviving z, pairs B,z):", counts)
print("largest surviving (q,B,z,R(B),seven-root minimum diameter):", maxq)
print("largest surviving q/R(q)^2 and corresponding row:", maxratio)
print("distinct surviving steps >100000:",len(over100k))
print("also outside earlier q/R^2 sweep:",len(remaining),sorted(remaining)[:20])
```
