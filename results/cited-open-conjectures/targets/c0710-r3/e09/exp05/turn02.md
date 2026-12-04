```python
from math import gcd, isqrt
from functools import lru_cache
from collections import Counter
import numpy as np

# Independent control: enumerate all four-hit reconstructions first, without
# assuming that any prime divides q. Apply the five forced primes only afterward.
U = (0, 1, 3, 11, 22, 25, 32, 36, 41, 42, 48, 49, 55)
forced = (5, 7, 11, 13, 17)
mods = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73)
qr = {p: {x*x % p for x in range(p)} for p in mods}

@lru_cache(None)
def bad(p, e, large):
    out = []
    for z in range(p):
        if large:
            n = (80*e*e-z)*(88*e*e-z)*(110*e*e-z)
        else:
            v = 3*z-e
            n = (v*v-3*z*z)**2 + 44*e*z*v*(v-z)
        if n % p not in qr[p]:
            out.append(z)
    return out

def candidates(e, L, large):
    mask = bytearray(b'\1')*(L+1)
    mask[0] = 0
    for p in mods:
        for r in bad(p, e % p, large):
            mask[r::p] = bytes((L-r)//p+1)
    return np.flatnonzero(np.frombuffer(mask, dtype=np.uint8)).tolist()

def roots(a, q, indices):
    out = []
    for i in indices:
        n = a+i*q
        x = isqrt(n)
        if x*x == n:
            out.append((i, x))
    return out

seen = {}
def record(e, u, branch):
    v = 3*u-e
    F = v*v-3*u*u
    a, q = F*F, 4*e*u*v*(v-u)
    full = roots(a, q, range(57))
    uh = [(i, x) for i, x in full if i in U]
    assert {0, 1, 3, 11} <= {i for i, x in uh}
    assert (e, u) not in seen
    seen[e, u] = (branch, a, q, tuple(p for p in forced if q % p == 0), uh, full)

raw = 0
for e in range(1, 1025):
    L = 1+isqrt(294*e**3-1)
    raw += L
    for u in candidates(e, L, False):
        v = 3*u-e
        F = v*v-3*u*u
        if v <= u or F <= 0 or gcd(u, e) != 1:
            continue
        n = F*F+44*e*u*v*(v-u)
        if isqrt(n)**2 == n:
            record(e, u, "direct")
    for h in candidates(e, L, True):
        # The quadratic discriminant from the first pass factors as 144*S.
        S = (80*e*e-h)*(88*e*e-h)*(110*e*e-h)
        s = isqrt(S)
        if s*s != S:
            continue
        for num in {880*e**3-8*e*h+s, 880*e**3-8*e*h-s}:
            u, rem = divmod(num, 6*h)
            if rem or u <= L or gcd(u, e) != 1:
                continue
            v = 3*u-e
            F = v*v-3*u*u
            if v <= u or F <= 0:
                continue
            B = 18*u*u+48*e*u-107*e*e
            n = F*F+44*e*u*v*(v-u)
            if (B+h) % 3 or B+h <= 0:
                continue
            assert ((B+h)//3)**2 == n
            record(e, u, "large")

print("Raw positions in each branch:", raw)
print("Four-hit reconstructions, before forced primes:", len(seen))
print("Counts by branch and number of forced primes dividing q:",
      sorted(Counter((br, len(ps)) for br, a, q, ps, uh, full in seen.values()).items()))
print("Counts by (U hits, full 57-term hits):",
      sorted(Counter((len(uh), len(full)) for br, a, q, ps, uh, full in seen.values()).items()))
for (e, u), row in sorted(seen.items())[:20]:
    print("(e,u), (branch,a,q,forced divisors,U roots,all roots):", (e, u), row)
print("All-five survivors:", [k for k, row in seen.items() if len(row[3]) == 5])
print("Wins:", [(k, row) for k, row in seen.items() if len(row[5]) > 12])
```
