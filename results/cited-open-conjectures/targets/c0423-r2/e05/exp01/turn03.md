```python
from fractions import Fraction
from math import isqrt, prod
import numpy as np
from sympy import primerange, factorint

lo, hi = 1_000_001, 10_000_000
primes = (11, 17, 23, 29, 41, 47, 191)
keep = np.ones(hi - lo + 1, dtype=bool)

def remove(r, m):
    keep[(r-lo) % m::m] = False

def retain(m, allowed):
    for r in range(m):
        if r not in allowed:
            remove(r, m)

retain(3, {2})  # 3 divides 20n+2
retain(7, {0, 1, 2, 5})
for q in map(int, primerange(3, isqrt(20*hi+2)+1)):
    if q != 5:
        remove(-2 * pow(20, -1, q*q), q*q)
print("squarefree branch after prior filters:", int(keep.sum()))

for p in primes:
    sq = {j*j % p for j in range(p)}
    allowed = {n for n in range(p) if -(20*n+2) % p not in sq}
    assert len(allowed) == (p-1)//2
    retain(p, allowed)
    print("after", p, ":", int(keep.sum()))
print("seven-filter CRT modulus, allowed classes, fraction:",
      prod(primes), prod((p-1)//2 for p in primes),
      prod(Fraction(p-1, 2*p) for p in primes))

def P(x, y, z):
    return x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2

roots = {j*j: j for j in range(isqrt(20*hi+2)+1)}
def first_witness(n):
    t = 20*n+2
    for w in range(isqrt(t)//5+1):
        if w % 3 == 0:
            continue  # v_3(t-25w²)=1 by squarefreeness
        R = t-25*w*w
        if any(q % 4 == 3 and e % 2 for q,e in factorint(R).items()):
            continue
        for u0 in range(1, isqrt(R//2)+1):
            v0 = roots.get(R-u0*u0)
            if v0 is None:
                continue
            u, v = (u0,v0) if u0 % 2 else (v0,u0)
            u = u if u % 5 == 1 else -u
            v = v if v % 5 == 1 else -v
            assert u % 10 == 1 and (v+5*w) % 10 == (v-5*w) % 10 == 1
            xyz = ((u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10)
            assert P(*xyz) == n
            return w, (u,v,w), xyz
        raise AssertionError(("two-square certificate and enumeration disagree", R))
    return None

ns = np.flatnonzero(keep) + lo
misses, max_record, first = [], None, None
for n in map(int, ns):
    witness = first_witness(n)
    if witness is None:
        misses.append(n)
        continue
    w, uvw, xyz = witness
    record = (n, 20*n+2, w, uvw, xyz)
    if first is None:
        first = record
    if max_record is None or w > max_record[2]:
        max_record = record
print("tested, misses:", len(ns), misses)
print("(n,t,least |w|,(u,v,w),(x,y,z)): first", first, "largest least |w|", max_record)
```
