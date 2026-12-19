```python
from fractions import Fraction
from functools import cache
from itertools import groupby, product
from math import comb, factorial, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

@cache
def N(ds):
    # 24^g g! prod_i (2d_i+1)!! times the intersection number.
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if rem or g < 0 or not n or 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return factorial(n-3)*prod(map(odd, ds)) // prod(map(factorial, ds))
    if n == 1:
        return odd(ds[0])

    d, rest = ds[0], ds[1:]
    groups = [(e, len(tuple(run))) for e, run in groupby(rest)]
    if d == 1:
        return 3*(2*g - 2 + len(rest))*N(rest)

    joins = 0
    for e, m in groups:
        if d == 0 and e == 0:
            continue
        i = rest.index(e)
        joined = tuple(sorted(rest[:i] + rest[i+1:] + (d+e-1,)))
        joins += m*(2*e+1)*N(joined)
    if d == 0:
        return joins  # string equation

    twice = 2*joins
    for a in range((d-2)//2 + 1):
        b = d-2-a
        twice += (1 + (a != b))*24*g*N((a,b) + rest)

    for counts in product(*(range(m+1) for e,m in groups)):
        left = tuple(e for (e,m),k in zip(groups,counts) for _ in range(k))
        right = tuple(e for (e,m),k in zip(groups,counts) for _ in range(m-k))
        mult = prod(comb(m,k) for (e,m),k in zip(groups,counts))
        shift = 2 + sum(left) - len(left)
        for a in range((-shift) % 3, d-1, 3):
            h = (a+shift)//3
            if 0 <= h <= g:
                twice += (mult*comb(g,h)*N((a,)+left)
                          * N((d-2-a,)+right))
    assert twice % 2 == 0
    return twice//2

def integral(ds):
    ds = tuple(sorted(ds))
    g, rem = divmod(sum(ds) - len(ds) + 3, 3)
    assert rem == 0 and g >= 0
    return Fraction(N(ds), 24**g * factorial(g) * prod(map(odd,ds)))

def v5int(k):
    assert k
    v = 0
    while k % 5 == 0:
        k //= 5
        v += 1
    return v

def v5(q):
    return v5int(q.numerator) - v5int(q.denominator)

assert integral((2,3)) == Fraction(29,5760)
assert integral((2,2,2)) == Fraction(7,240)

@cache
def B(a,b,c):
    return integral((0,) + (6,)*a + (7,)*b + (12,)*c)

for j in range(4):
    q = B(0,j,2)
    print(f"B_{j} = {q}; v5 = {v5(q)}", flush=True)

for r in range(3):
    terms = []
    S = Fraction(0)
    for a in range(r+1):
        c = 2-a
        for b in range(4+r):
            h = 8-2*a+2*b
            if h >= 11:
                continue  # Both genera are even: count each unordered split once.
            mult = comb(r,a)*comb(3+r,b)*comb(4-r,c)
            q = mult*B(a,b,c)*B(r-a,3+r-b,4-r-c)
            terms.append((a,b,c,h,mult,v5(q)))
            S += q
    assert sum(t[4] for t in terms) == 3*2**(3+r)
    if r == 0:
        assert S == 6*B(0,0,2)*B(0,3,2) + 18*B(0,1,2)*B(0,2,2)
    print(f"r={r}; (sixes,sevens,twelves,h,multiplicity,v5(term)) = {terms}")
    print(f"S_{r} = {S}; v5 = {v5(S)}; signal = {v5(S) <= -11}", flush=True)
```
