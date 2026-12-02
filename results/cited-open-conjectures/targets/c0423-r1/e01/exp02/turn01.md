```python
from fractions import Fraction
from itertools import count
from math import gcd, isqrt
from sympy import factorint, isprime

primes = []
for p in count(10**7 + 1, 10):
    if isprime(p):
        primes.append(p)
        if len(primes) == 256:
            break

def class_numbers(ps):
    # For [a,2k,d] of discriminant -8p, a*d = k*k + 2*p.
    # Reduction requires |2k| <= a <= d, with nonnegative middle
    # coefficient when either inequality is an equality.
    h = dict.fromkeys(ps, 0)
    for a in range(1, isqrt(8 * max(ps) // 3) + 1):
        targets = {}
        for p in ps:
            targets.setdefault((-2*p) % a, []).append(p)
        for k in range(a // 2 + 1):
            s = k*k
            for p in targets.get(s % a, ()):
                d = (s + 2*p) // a
                if d >= a and gcd(gcd(a, 2*k), d) == 1:
                    h[p] += 1 if k == 0 or 2*k == a or a == d else 2
    return h

def r2(m):
    assert m > 0
    r = 4
    for q, e in factorint(m).items():
        if q % 4 == 3 and e % 2:
            return 0
        if q % 4 == 1:
            r *= e + 1
    return r

def witness(t, w):
    m = t - 25*w*w
    for u in range(1, isqrt(m) + 1, 2):
        v = isqrt(m - u*u)
        if u*u + v*v != m:
            continue
        u = u if u % 5 == 1 else -u
        v = v if v % 5 == 1 else -v
        assert u % 10 == (v + 5*w) % 10 == (v - 5*w) % 10 == 1
        x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
        assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == (t-2)//20
        return x, y, z
    raise AssertionError("positive r2 but no witness")

h = class_numbers(primes)
h.update(class_numbers([11]))
ranked = sorted(primes, key=lambda p: (h[p], p))
selected = ranked[:32]
print("256-prime endpoints:", primes[0], primes[-1])
print("h range:", h[ranked[0]], h[ranked[-1]],
      "rank 32 and 33 (h,p):", [(h[p], p) for p in ranked[31:33]])
print("p h R 12h-R r_f n P-witness")
rows = []
for p in [11] + selected:
    t = 2*p
    terms = []
    for c in range(2, isqrt(t) + 1, 2):
        if c % 5 in (2, 3):
            r = r2(t - c*c)
            if r:
                terms.append((c, r))
    R = 6 * sum(r for c, r in terms)
    deficit = 12*h[p] - R

    # Independent lattice count: choose the coordinate 5w directly.
    rf = 0
    first_w = None
    for w in range(isqrt(t)//5 + 1):
        r = r2(t - 25*w*w)
        rf += (1 if w == 0 else 2) * r
        if r and first_w is None:
            first_w = w
    # A non-missed triple has exactly one coordinate divisible by 5.
    assert deficit == 3*rf
    xyz = None if first_w is None else witness(t, first_w)
    print(p, h[p], R, deficit, rf, (p-1)//10, xyz)
    if deficit == 0:
        print("equality certificate (p, nonzero (c,r2) terms):", p, terms)
    if p == 11:
        assert (h[p], R, terms) == (2, 24, [(2, 4)])
    else:
        rows.append((p, R, 12*h[p], deficit))

print("eligible equalities:", [p for p, R, total, d in rows if d == 0])
print("minimum absolute deficit (deficit,p):", min((d,p) for p,R,total,d in rows))
ratios = sorted((Fraction(R,total), p) for p,R,total,d in rows)
print("missed-fraction extrema (fraction,p):", ratios[0], ratios[-1])
```
