```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

# Exact maximum scalar denominator cost in Buryak's formula, before
# polynomial cancellation and Gaussian moments, for each marking count.
g, p = 21, 7
cost = [vp(4**k * factorial(2*k+1), p) for k in range(g+1)]
exp_cost = [vp(24**ell * factorial(ell), p) for ell in range(g+1)]
best = [0] + [-1000]*g
by_n = {}
for n in range(2, 3*g-2):
    best = [max(best[h-k] + cost[k] for k in range(h+1))
            for h in range(g+1)]
    by_n[n] = max(best[g-ell] + exp_cost[ell] for ell in range(g+1))
print("Raw maximum 7-cost -> marking counts:",
      {e: (min(ns), max(ns)) for e in sorted(set(by_n.values()))
       if (ns := [n for n in by_n if by_n[n] == e])}, flush=True)
print("k with 6*v7((2k+1)!)=2k:", [k for k in range(g+1) if 6*cost[k] == 2*k])
print("ell with 6*v7(24^ell ell!)=2ell:",
      [ell for ell in range(g+1) if 6*exp_cost[ell] == 2*ell], flush=True)

# Independent exact DVV extraction of the recorded lower-bound witness.
@cache
def odd(m):
    return prod(range(1, m+1, 2))

def integral(ds):
    return value(tuple(sorted(ds)))

@cache
def value(ds):
    n = len(ds)
    t = sum(ds)-n+3
    if not n or t < 0 or t % 3:
        return Fraction(0)
    genus = t//3
    if 2*genus-2+n <= 0:
        return Fraction(0)
    if genus == 0:
        return Fraction(factorial(n-3), prod(factorial(d) for d in ds))
    if n == 1:
        return Fraction(1, 24**genus * factorial(genus))
    d, rest = ds[0], ds[1:]
    counts = Counter(rest)
    if d == 1:
        return (2*genus-2+len(rest)) * value(rest)
    joined = Fraction(0)
    for j, count in counts.items():
        if d+j == 0:
            continue
        r = list(rest)
        r.remove(j)
        joined += (count * (odd(2*d+2*j-1)//odd(2*j-1))
                   * integral(r + [d+j-1]))
    if d == 0:
        return joined
    pairs = list(counts.items())
    splits = []
    for sizes in product(*(range(c+1) for _,c in pairs)):
        left = tuple(j for (j,c),s in zip(pairs,sizes) for _ in range(s))
        right = tuple(j for (j,c),s in zip(pairs,sizes) for _ in range(c-s))
        mult = prod(comb(c,s) for (_,c),s in zip(pairs,sizes))
        splits.append((left,right,mult))
    cut = Fraction(0)
    for a in range(d-1):
        b = d-2-a
        u = integral((a,b)+rest)
        for left,right,mult in splits:
            v = integral((a,)+left)
            if v:
                u += mult*v*integral((b,)+right)
        cut += odd(2*a+1)*odd(2*b+1)*u
    return (joined + cut/2) / odd(2*d+1)

assert integral((2,3)) == Fraction(29,5760)
assert integral((2,2,2)) == Fraction(7,240)
profile = (3,)*7+(47,)
I = integral(profile)
assert I == Fraction(4418012802473031180821050067,
                     120479517427809172526284573778110568202240000000)
unit = 7**7 * I
assert unit.denominator % 7
print("profile =", profile, "sum =", sum(profile), "dimension =", 3*g-3+len(profile))
print("integral =", I)
print("v7(numerator), v7(denominator) =", vp(I.numerator,7), vp(I.denominator,7))
print("7^7 I modulo 7 =", unit.numerator * pow(unit.denominator,-1,7) % 7)
```
