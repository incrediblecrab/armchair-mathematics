```python
from functools import cache
from itertools import permutations
from math import prod
from fractions import Fraction
import sympy as sp
from sympy.polys.fields import field

# z=q^h. Keep [2h]! out of the computation until the six matchings are summed.
K, z, q = field("z,q", sp.ZZ)
one = K.one

@cache
def B(a, b):
    return (one - z**a * q**b) / (one - q)  # [ah+b]

# Write H=2h, v=2-j. The difference of the two matchings in group e,
# before the shared [7-e], branching factor, and two-variable denominator,
# is q^(h+l-v)[s-l][2+e+v][H+7-v].
R = K.zero
for e, sign in ((0, 1), (1, -1), (3, 1)):
    l, s = sorted({0, 1, 3} - {e})
    for j in range(min(e, 2) + 1):
        v = 2 - j
        small = prod(B(0, b) for b in
                     (7-e, s-l, 2+e+v, e-j+1, j+1, v+1)) / B(0, 3)
        large = (prod(B(2, b) for b in (7-v, -e+j, 2+j, 4-e+j))
                 / prod(B(2, b) for b in (-e+2*j, 0, 2-e+2*j, 4)))
        R += sign * z * q**(1+l-v) * small * large

# C*/[H]!, from the cells outside column one of (H+3,4,2).
R *= B(2, 7)*B(2, 4)*B(2, 3)*B(0, 6)*B(0, 3)*B(0, 2)**2
print("F/[2h]! numerator =", sp.factor(R.numer.as_expr()), flush=True)
print("F/[2h]! denominator =", sp.factor(R.denom.as_expr()), flush=True)

def specialize(poly, h):
    a = [0] * (1 + max(i*h+j for (i,j), c in poly.terms()))
    for (i,j), c in poly.terms():
        a[i*h+j] += int(c)
    while a and not a[-1]:
        a.pop()
    return a

def times_bracket(a, r):
    acc, out = 0, []
    for i in range(len(a)+r-1):
        if i < len(a):
            acc += a[i]
        if i >= r:
            acc -= a[i-r]
        out.append(acc)
    return out

def full_coeffs(h):
    a, b = specialize(R.numer, h), specialize(R.denom, h)
    for r in range(2, 2*h+1):
        a = times_bracket(a, r)
    v = next(i for i, t in enumerate(b) if t)
    assert not any(a[:v])
    a, b = a[v:], b[v:]
    bd = [(i, t) for i, t in enumerate(b) if t]
    out = []
    for d in range(len(a)-len(b)+1):
        c, rem = divmod(a[d], b[0])
        assert rem == 0
        out.append(c)
        if c:
            for i, t in bd:
                a[d+i] -= c*t
    assert not any(a)
    return out

# Independent numerical cross-check of the algebraic grouping: use all six
# original matchings and the unsimplified branching formula at an exact q.
def direct(h, Q):
    def br(n):
        return n if Q == 1 else (Q**n-1)//(Q-1)
    theta = (2*h+1, 2, 0)
    total = Fraction()
    for a, b, e in permutations((3, 1, 0)):
        # Right endpoints are in the order (3,1,0) in the alternant.
        cross = sum(u > v for i, u in enumerate((a,b,e)) for v in (a,b,e)[i+1:])
        m = Fraction()
        for j in range(min(e,2)+1):
            nu = (theta[0]-e+j, 2-j)
            p = Fraction(br(h+a-nu[1]+1)*br(h+b-nu[1]), br(nu[0]-nu[1]+1))
            for i in range(2):
                for t in range(i,2):
                    f = 2*(t-i)+1
                    p *= Fraction(br(theta[i]-nu[t]+f)*br(nu[i]-theta[t+1]+f),
                                  br(nu[i]-nu[t]+f)*br(theta[i]-theta[t+1]+f))
            m += p
        total += (-1)**cross * Q * br(h+7-a)*br(h+6-b)*br(7-e)*m
    mu = (2*h+3,4,2)
    cells = prod(br(row-c+2*(1+sum(other>=c for other in mu[i+1:])))
                 for i,row in enumerate(mu) for c in range(2,row+1))
    return cells*total

tested = positives = zeros = negatives = 0
for h in range(6, 33):
    a = full_coeffs(h)
    H = 2*h
    mu = (H+3,4,2)
    D = sum(row-c+2*(1+sum(other>=c for other in mu[i+1:]))-1
            for i,row in enumerate(mu) for c in range(1,row+1))
    assert len(a) <= D+1
    a.extend([0]*(D+1-len(a)))
    assert a == a[::-1]
    if h in (6, 8):
        assert sum(a) == direct(h, 1)
        assert sum(c << d for d,c in enumerate(a)) == direct(h, 2)
    low = next(d for d,c in enumerate(a) if c)
    if h in (6, 7, 12, 24, 32):
        print("h,D,support,first 6 coefficients =", h,D,(low,D-low),a[low:low+6],
              flush=True)
        if h == 6:
            print("h=6 center =", D//2, a[D//2], flush=True)
    tested += 1
    positives += sum(c>0 for c in a)
    zeros += a.count(0)
    negatives += sum(c<0 for c in a)
    if min(a)<0:
        d = next(d for d,c in enumerate(a) if c<0)
        print("NEGATIVE h,d,coefficient =", h,d,a[d], flush=True)
        break
print("profiles, positive, zero, negative =", tested, positives, zeros, negatives)
```
