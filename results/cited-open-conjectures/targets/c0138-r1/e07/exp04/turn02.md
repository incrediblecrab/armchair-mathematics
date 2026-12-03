```python
from itertools import product
from math import gcd
from ctypes.util import find_library
from shutil import which
from importlib.util import find_spec

# Work in Z[A], A^5=2. Use integer determinants, not approximate norms.
def norm(c):
    m = [[c[(i-j)%5] * (1 if i >= j else 2) for j in range(5)]
         for i in range(5)]
    prev = sign = 1
    for i in range(4):
        if not m[i][i]:
            t = next((t for t in range(i+1,5) if m[t][i]), None)
            if t is None:
                return 0
            m[i],m[t] = m[t],m[i]
            sign = -sign
        pivot = m[i][i]
        for j in range(i+1,5):
            for k in range(i+1,5):
                m[j][k] = (m[j][k]*pivot - m[j][i]*m[i][k])//prev
        prev = pivot
    return sign*m[4][4]

def evaluate(c,r,l):
    return sum(v*pow(r,i,l) for i,v in enumerate(c)) % l

primes = (3,109,151,7)
roots = {l:[r for r in range(l) if pow(r,5,l)==2] for l in primes}
reps = {}
units = []
for c in product(range(-3,4), repeat=5):
    if not any(c) or next(v for v in c if v)<0:
        continue
    n = norm(c)
    if abs(n)==1:
        units.append(c)
    if abs(n) not in primes:
        continue
    l = abs(n)
    r, = [r for r in roots[l] if evaluate(c,r,l)==0]
    cost = sum(abs(v)*2**i for i,v in enumerate(c))
    if (l,r) not in reps or (cost,c)<reps[l,r]:
        reps[l,r] = (cost,c)

print("linear primes", roots)
print("generators (coefficients in ascending degree, signed norm)")
for l in primes:
    for r in roots[l]:
        e = reps.get((l,r))
        print(l,r, (e[1],norm(e[1])) if e else None)
print("small units", sorted(units,key=lambda c:(sum(map(abs,c)),c))[:30])
print("exact-arithmetic backends", {p:which(p) for p in ("fplll","flatter","gp","gap","Singular")},
      {p:find_library(p) for p in ("pari","fplll","flint","gmp","mpfr")},
      {p:bool(find_spec(p)) for p in ("fpylll","gmpy2","mpmath","z3")})
```
