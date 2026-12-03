```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, lcm, prod

G = 14
U = [1 << (6*d) for d in range(48)]  # six bits per exponent multiplicity
odd = [prod(range(1, 2*d+2, 2)) for d in range(48)]  # (2d+1)!!
small_mask = U[4] - 1
scale = [24**g * factorial(g) for g in range(G+1)]

def groups(x):
    while x:
        d = ((x & -x).bit_length()-1)//6
        m = (x >> (6*d)) & 63
        yield d, m
        x -= m*U[d]

@cache
def choices(x):
    # Submultiset, sum(d-1), number of labeled choices.
    if not x:
        return ((0, 0, 1),)
    d, m = next(groups(x))
    rest = choices(x-m*U[d])
    return tuple((j*U[d]+z, j*(d-1)+w, b*t)
                 for j in range(m+1) for b in (comb(m,j),)
                 for z,w,t in rest)

@cache
def F(g, x):
    # F = 24^g g! prod_i (2d_i+1)!! <prod_i tau_{d_i}>_g.
    k = ((x & -x).bit_length()-1)//6
    if g == 0:
        gs = list(groups(x))
        n = sum(m for d,m in gs)
        return (factorial(n-3)*prod(odd[d]**m for d,m in gs)
                // prod(factorial(d)**m for d,m in gs))
    R = x-U[k]
    if not R:
        assert k == 3*g-2
        return odd[k]
    gs = list(groups(R))
    if k == 0:
        return sum(m*(2*d+1)*F(g,R-U[d]+U[d-1]) for d,m in gs if d)
    if k == 1:
        return 3*(2*g-2+sum(m for d,m in gs))*F(g,R)

    v = sum(m*(2*d+1)*F(g,R-U[d]+U[k+d-1]) for d,m in gs)
    K = k-2
    v += 12*g*sum(F(g-1,R+U[r]+U[K-r]) for r in range(K+1))

    # Orient each separating split by putting one fixed labeled mark on
    # the left. This accounts for the DVV factor 1/2, even for equal degrees.
    a = gs[-1][0]
    free = R-U[a]
    high_choices = choices(free & ~small_mask)
    for z,w,b in choices(free & small_mask):
        for zz,ww,bb in high_choices:
            e = a-1+w+ww
            for r in range((-e-2) % 3, K+1, 3):
                h = (e+r+2)//3
                left = U[a]+z+zz
                v += (comb(g,h)*b*bb*F(h,left+U[r])
                      * F(g-h,R-left+U[K-r]))
    return v

def integral(g, ds):
    assert sum(d-1 for d in ds) == 3*g-3
    return Fraction(F(g,sum(U[d] for d in ds)),
                    scale[g]*prod(odd[d] for d in ds))

def partitions(n, lo=1):
    if n >= lo:
        yield (n,)
    for j in range(lo, n//2+1):
        for tail in partitions(n-j,j):
            yield (j,)+tail

def v5(n):
    e = 0
    while n % 5 == 0:
        e += 1
        n //= 5
    return e

assert integral(2,(2,3)) == Fraction(29,5760)
assert integral(2,(2,2,2)) == Fraction(7,240)
assert integral(12,(3,)*7+(20,)) == Fraction(522116779969752706783,28759773605894553600000)

P = list(partitions(39))
restricted = [p for p in P if p[0] >= 2 and 9 <= len(p) <= 19]
assert len(set(P)) == len(P) == 31185 and len(restricted) == 1684

def scan(name, ps):
    hist = Counter()
    D = 1
    best = -1
    for p in ps:
        ds = tuple(j+1 for j in p)
        I = integral(G,ds)
        e = v5(I.denominator)
        hist[e] += 1
        D = lcm(D,I.denominator)
        if e > best:
            best, witness = e, (ds,I)
        if e >= 8:
            print("HIT", name, "partition", p, "degrees", ds,
                  "integral", str(I), "denominator exponent", e, flush=True)
            return True
    assert v5(D) == best
    print(name, "count", sum(hist.values()), "histogram", sorted(hist.items()),
          "maximum", best, "degrees", witness[0], "integral", str(witness[1]),
          "lcm", D, flush=True)
    return False

if not scan("restricted",restricted):
    if not scan("all",P):
        I = integral(G,(2,)*7+(33,))
        print("one-tail", str(I), "denominator exponent", v5(I.denominator),
              "denominator / 5^7", I.denominator//5**7)
```
