```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def df(t):
    return prod(range(t, 0, -2))

def I(ds):
    return correlator(tuple(sorted(ds)))

@cache
def correlator(ds):
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if rem or g < 0 or 2*g - 2 + n <= 0 or not n:
        return Q(0)
    if g == 0:
        return Q(factorial(n-3), prod(factorial(b) for b in ds))
    if n == 1:
        return Q(1, 24**g * factorial(g))
    d, rest = ds[0], ds[1:]
    m = Counter(rest)
    if d == 1:
        return (2*g-2+len(rest)) * I(rest)
    ans = Q(0)
    for b, count in m.items():
        if d+b == 0:
            continue
        j = rest.index(b)
        joined = rest[:j] + rest[j+1:] + (d+b-1,)
        ans += count * (df(2*(d+b)-1)//df(2*b-1)) * I(joined)
    if d >= 2:
        keys = tuple(m)
        splits = []
        for sizes in product(*(range(m[b]+1) for b in keys)):
            L = tuple(b for b,t in zip(keys,sizes) for _ in range(t))
            R = tuple(b for b,t in zip(keys,sizes) for _ in range(m[b]-t))
            mult = prod(comb(m[b],t) for b,t in zip(keys,sizes))
            splits.append((L,R,mult))
        for u in range(d-1):
            v = d-2-u
            term = I(rest+(u,v))
            for L,R,mult in splits:
                # The dimensions of the two factors determine their genera.
                left = I(L+(u,))
                if left:
                    term += mult * left * I(R+(v,))
            ans += Q(df(2*u+1)*df(2*v+1),2) * term
    return ans / df(2*d+1)

assert I((2,2,2)) == Q(7,240)
assert I((2,2,2,2,2,2)) == Q(245,576)
assert I((8,8,8,49)) == Q(7107750972623910716778667973,
    1635403895466826106387471229399645374237966667350016000000)

def vp(t,p):
    assert t
    j = 0
    while t % p == 0:
        j += 1
        t //= p
    return j

g = 22
for p in (5,7):
    s = (p-1)//2
    k = g//s
    print("p, target exponent:", p, k, flush=True)
    for r in range(k+3):
        last = 3*g-2-r*(s-1)
        ds = (s,)*r + (last,)
        assert min(ds)>=2 and sum(ds)==3*g-3+len(ds)
        val = I(ds)
        e = vp(val.denominator,p)-vp(val.numerator,p)
        scaled = val * p**k
        res = (scaled.numerator * pow(scaled.denominator,-1,p)) % p if e<=k else None
        print("r,last,-valuation,scaled residue:",r,last,e,res,flush=True)
        if e>=k:
            print("exact witness:",ds,val,flush=True)
            break
```

