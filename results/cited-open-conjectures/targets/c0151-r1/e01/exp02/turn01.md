```python
from itertools import combinations, product
from fractions import Fraction as F
from math import gcd, prod
import sympy as sp

A = sp.Matrix(5, 5, lambda i, j: int((i-j) % 5 in (1, 4)))
T = A - sp.ones(5)
minors = [(k, I, int((-1)**k * T.extract(I, I).det()))
          for k in range(1, 6) for I in combinations(range(5), k)]
H = 1 << 18

def canonical(a):
    b = a[::-1]
    return min(t[i:]+t[:i] for t in (a, b) for i in range(5))

def quintic(a):
    c = [1, 0, 0, 0, 0, 0]
    for k, I, v in minors:
        if v:
            c[k] += v * prod(a[i] for i in I)
    return c

def above(z, c):
    # Sign variations of q(x+z) count roots strictly above z exactly:
    # all roots are real since the quotient is similar to a symmetric matrix.
    _, b, d, e, f, g = c
    seq = (1, 5*z+b, (10*z+4*b)*z+d,
           ((10*z+6*b)*z+3*d)*z+e,
           (((5*z+4*b)*z+3*d)*z+2*e)*z+f,
           ((((z+b)*z+d)*z+e)*z+f)*z+g)
    signs = [x > 0 for x in seq if x]
    return sum(s != t for s, t in zip(signs, signs[1:]))

def energy(c, bound):
    q = [v * H**k for k, v in enumerate(c)]
    low = high = 0
    for j in range(1, above(0, q)+1):
        l, u = 0, bound*H
        while u-l > 1:
            z = (u+l)//2
            if above(z, q) >= j:
                l = z
            else:
                u = z
        low += l*l
        high += u*u
    return F(low, H*H), F(high, H*H)

bases = set()
for cuts in combinations(range(1, 32), 4):
    p = (0,) + cuts
    for n in range(cuts[-1]+1, 33):
        a = tuple(y-x for x, y in zip(p, cuts+(n,)))
        if gcd(*a) == 1 and len(set(a)) > 1:
            bases.add(canonical(a))
grid = (1, 2, 4, 8, 16, 32, 128, 512, 2048)
for a in product(grid, repeat=5):
    if min(a) == 1 and max(a) > 1:
        bases.add(canonical(a))

best_ratio = best_L = None
positive, ambiguous, survivors = [], [], []
for a in sorted(bases):
    n = sum(a)
    m = sum(x*y for x, y in zip(a, a[1:]+a[:1]))
    deficit = n*n-4*m
    assert deficit > 0
    c = quintic(a)
    lo, hi = energy(c, n)
    item = (hi/deficit, a, lo/deficit, c, deficit)
    if best_ratio is None or item > best_ratio:
        best_ratio = item
    item = ((hi-deficit)/(n*n), a, (lo-deficit)/(n*n), c)
    if best_L is None or item > best_L:
        best_L = item
    if lo > deficit:
        positive.append((a, lo-deficit, hi-deficit))
    elif hi >= deficit:
        ambiguous.append(a)
    # K >= 3/4 for every r >= 2. Passing this rejection test once
    # excludes every finite copy count, not just an initial segment.
    if 8*hi > 3*deficit:
        survivors.append((a, lo/deficit, hi/deficit))
print("Primitive nonuniform dihedral representatives:", len(bases))
print("Certified L>0:", len(positive), positive[:4], "unresolved signs:", ambiguous[:5])
print("Largest upper bound on P(C)/(N^2-4m):", best_ratio)
print("Largest upper bound on L/N^2:", best_L)
print("Not excluded for every r>=2:", len(survivors), survivors[:8])
```
