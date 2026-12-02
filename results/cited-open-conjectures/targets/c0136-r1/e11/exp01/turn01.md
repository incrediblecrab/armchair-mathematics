```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import groupby, product
from math import comb, factorial, prod

def groups(ds):
    return [(d, sum(1 for _ in it)) for d, it in groupby(ds)]

def lower(ds, d):
    a = list(ds)
    a[a.index(d)] = d - 1
    return tuple(a)  # first occurrence was lowered, so still sorted

def halfsplit(ds, z):
    # Fix the last labeled insertion on the right. Swapping the two
    # components recovers the other half of the ordered splitting sum.
    opts = [
        [(k*(d,), (m-k)*(d,), comb(m,k), k*(d-1)) for k in range(m+1)]
        for d, m in groups(ds[:-1])
    ]
    total = Q(0)
    zeros = (0,)*z
    for parts in product(*opts):
        if (3-z + sum(v[3] for v in parts)) % 3:
            continue
        left = zeros + tuple(x for v in parts for x in v[0])
        a = F(left)
        if a:
            right = zeros + tuple(x for v in parts for x in v[1]) + ds[-1:]
            total += prod(v[2] for v in parts) * a * F(right)
    return total

@cache
def F(ds):
    n = len(ds)
    g, rem = divmod(sum(ds)-n+3, 3)
    if rem or g < 0 or 2*g-2+n <= 0:
        return Q(0)
    if g == 0:
        return Q(factorial(n-3), prod(factorial(d) for d in ds))
    if n == 1:
        return Q(1, 24**g * factorial(g))
    if ds[0] == 0:
        rest = ds[1:]
        return sum((m*F(lower(rest,d)) for d,m in groups(rest) if d), Q(0))
    if ds[0] == 1:
        return (2*g-3+n)*F(ds[1:])

    # Differentiate F_01 = F_00^2/2 + F_0000/12 at the profile D.
    # String on <tau_0 D> isolates the desired term with coefficient 1.
    D = ds[:-1] + (ds[-1]+1,)
    rhs = F((0,0,0,0)+D)/12 + halfsplit(D, 2)
    other = sum((m*F(lower(D,d)) for d,m in groups(ds[:-1])), Q(0))
    return rhs/(2*g-1+n) - other

def v5(a):
    assert a
    v = 0
    while a % 5 == 0:
        a //= 5
        v += 1
    return v

def valuation(x):
    return v5(x.numerator)-v5(x.denominator)

def residue(x, e, mod):
    y = x * Q(5)**e
    assert y.denominator % 5
    return y.numerator * pow(y.denominator, -1, mod) % mod

def show(label, x):
    if not x:
        print(label, "= 0", flush=True)
        return
    e = -valuation(x)
    print(label, "e=-v5:", e, "unit mod 125:", residue(x,e,125),
          "5^26 times term mod 125:", residue(x,26,125) if e <= 26 else "nonintegral",
          flush=True)

Iprof = (2,)*26 + (125,)
I = F(Iprof)
print("I =", I, flush=True)
show("KdV I", I)

R = Iprof[1:]
H = F((0,0)+R)
J2 = Q(25*5*7,15)*F((2,)*24+(3,125))
J125 = Q(251*253,15)*F((2,)*25+(126,))
S = halfsplit(R,1)/15
assert I == J2 + J125 + H/30 + S
for label,x in [("H",H), ("DVV handle H/30",H/30), ("DVV join 2",J2),
                ("DVV join 125",J125), ("DVV separating sum",S)]:
    show(label,x)

if -valuation(I) <= 25:
    seeds = [
        (2,)*25+(123,), (2,)*26+(122,),
        (2,)*25+(4,120), (2,)*24+(3,3,120),
        (2,)*23+(3,3,3,119), (2,)*23+(3,3,5,117)
    ]
    lifts = set()
    for ds in seeds:
        assert sum(d-1 for d in ds) == 147 and -valuation(F(ds)) == 25
        for da,ma in groups(ds):
            r = list(ds)
            r.remove(da)
            lifts.add(tuple(sorted(r+[2,da+2])))
            for db in set(r):
                s = r.copy()
                s.remove(db)
                lifts.add(tuple(sorted(s+[2,da+1,db+1])))
    hist = Counter()
    print("Explicit seeds:", len(seeds), "distinct lifts:", len(lifts), flush=True)
    for ds in sorted(lifts, key=lambda a: (len(set(a)), a)):
        assert sum(d-1 for d in ds) == 150
        x = F(ds)
        e = -valuation(x)
        hist[e] += 1
        print("lift", groups(ds), "e", e, "unit mod 5", residue(x,e,5), flush=True)
    print("Exact lift histogram:", sorted(hist.items()), flush=True)
```
