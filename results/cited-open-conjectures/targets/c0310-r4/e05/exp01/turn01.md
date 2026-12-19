```python
from itertools import combinations
from math import prod, factorial
from fractions import Fraction
from importlib.util import find_spec
from ctypes.util import find_library
from collections import Counter

prefixes = [(u,v,w) for u,v,w in combinations(range(37), 3)
            if u+v+2*w+7 <= 80]
base = 1 << 384
N = max(w for u,v,w in prefixes) + 3
F = [prod(h + (n+1-h)*base for h in range(1,n+1)) for n in range(N+1)]
F0 = [factorial(n) for n in range(N+1)]
F1 = [(n+1)**n for n in range(N+1)]

def det3(F, rows, cols):
    a,b,c = rows
    u,v,w = cols
    return (F[u+a]*(F[v+b]*F[w+c] - F[v+c]*F[w+b])
          - F[u+b]*(F[v+a]*F[w+c] - F[v+c]*F[w+a])
          + F[u+c]*(F[v+a]*F[w+b] - F[v+b]*F[w+a]))

def cofactor(i, cols):
    rows = tuple(j for j in range(4) if j != i)
    d = sum(cols) + sum(rows)
    assert 12*(cols[-1]+4)**d < base
    x = det3(F, rows, cols)
    coeff = []
    for _ in range(d+1):
        a = x % base
        if 2*a >= base:
            a -= base
        coeff.append(a)
        x = (x-a) >> 384
    assert x == 0 and coeff == coeff[::-1] and min(coeff) > 0
    assert coeff[0] == det3(F0, rows, cols)
    assert sum(coeff) == det3(F1, rows, cols)
    return coeff

def maxratio(p, q):
    den = [x+y for x,y in zip([0]+q, q+[0])]
    assert len(den) == len(p)
    k = 0
    for j in range(1,len(p)):
        if p[j]*den[k] > p[k]*den[j]:
            k = j
    m = (len(p)-1)//2
    return Fraction(p[k], den[k]), p[m]*den[k] == p[k]*den[m]

def ceil2(r):
    return -((-2*r.numerator)//r.denominator)

records = []
central = [0,0]
drivers = Counter()
for u,v,w in prefixes:
    C0,C1,C2,C3 = [cofactor(i,(u,v,w)) for i in range(4)]
    A,ca = maxratio(C2,C3)
    B,cb = maxratio(C0,C1)
    central[0] += ca
    central[1] += cb
    za,zb = ceil2(A)-4,ceil2(B)-2
    Z = max(w+1,za,zb)
    drivers[(za == Z,zb == Z)] += 1
    records.append((u,v,w,Z,A,B))

counts = [0,0,0,0]
by_u = Counter()
for u,v,w,Z,A,B in records:
    by_u[u] += Z-w-1
    for z in range(w+1,Z):
        S = u+v+w+z+6
        counts[0] += 1
        counts[1] += S//2+1
        counts[2] += S <= 80
        counts[3] = max(counts[3],S)
peak = max(r[3] for r in records)
print("prefixes:",len(records), "ranges u,v,w:",
      [(min(r[i] for r in records),max(r[i] for r in records)) for i in range(3)])
print("all cofactor coefficients strictly positive; central maxima A,B:",central)
print("cutoff drivers (A,B):",dict(drivers))
print("highest cutoff with exact ratios:",[r for r in records if r[3]==peak])
print("first prefix with exact ratios:",records[0])
print("direct minors, coefficients through center, minors of S<=80, max direct S:",counts)
print("direct workload by u:",sorted(by_u.items()))
print("arithmetic backends:", {m:find_spec(m) is not None for m in ("flint","gmpy2")},
      "GMP:", bool(find_library("gmp")))
```
