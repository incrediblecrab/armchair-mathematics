```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def df(d):
    return prod(range(2*d+1, 0, -2))

def genus(ds):
    g, rem = divmod(sum(ds)-len(ds)+3, 3)
    return g if not rem and ds and 2*g-2+len(ds)>0 else -1

# Integer-normalized DVV:
# A = 2^(2g-2+n) 24^g g! prod_i (2d_i+1)!! <prod_i tau_d_i>.
@cache
def A(ds):
    n = len(ds)
    g = genus(ds)
    if g < 0:
        return 0
    if g == 0:
        return ((1 << (n-2)) * (factorial(n-3)//prod(factorial(b) for b in ds))
                * prod(df(b) for b in ds))
    d, rest = ds[0], ds[1:]
    if n == 1:
        return (1 << (2*g-1))*df(d)
    if d == 1:
        return 6*(2*g-2+len(rest))*A(rest)
    counts = Counter(rest)
    ans = 0
    for b, t in counts.items():
        if d+b:
            j = rest.index(b)
            child = tuple(sorted(rest[:j]+rest[j+1:]+(d+b-1,)))
            ans += 2*t*(2*b+1)*A(child)
    if d < 2:
        return ans
    for u in range(d-1):
        v = d-2-u
        ans += 24*g*A(tuple(sorted(rest+(u,v))))
    keys = tuple(counts)
    for sizes in product(*(range(counts[b]+1) for b in keys)):
        L = tuple(b for b,t in zip(keys,sizes) for _ in range(t))
        R = tuple(b for b,t in zip(keys,sizes) for _ in range(counts[b]-t))
        mult = prod(comb(counts[b],t) for b,t in zip(keys,sizes))
        # Only one residue class of u mod 3 gives an integral left genus.
        for u in range((len(L)-2-sum(L))%3, d-1, 3):
            left = tuple(sorted(L+(u,)))
            h = genus(left)
            if 0 <= h <= g:
                right = tuple(sorted(R+(d-2-u,)))
                if genus(right) == g-h:
                    ans += mult*comb(g,h)*A(left)*A(right)
    return ans

def I(ds):
    ds = tuple(sorted(ds))
    g = genus(ds)
    return Fraction(A(ds), (1 << (2*g-2+len(ds))) * 24**g *
                    factorial(g) * prod(df(b) for b in ds))

assert I((2,3)) == Fraction(29,5760)
assert I((2,2,2)) == Fraction(7,240)
print("exact genus-3 calibration <tau_2^6> =", I((2,)*6), flush=True)

def vp(t,p):
    assert t
    v = 0
    while t%p == 0:
        t //= p
        v += 1
    return v

g = 22
found = set()
for offset in (0,-1,1,-2,2,3,-3,4):
    for p in (5,7):
        if p in found:
            continue
        s = (p-1)//2
        k = g//s
        r = k+offset
        last = 3*g-2-r*(s-1)
        ds = (s,)*r + (last,)
        assert min(ds)>=2 and genus(ds)==g
        z = I(ds)
        e = vp(z.denominator,p)-vp(z.numerator,p)
        w = z * p**k
        residue = w.numerator*pow(w.denominator,-1,p)%p if e<=k else None
        print("p,r,last,-valuation,scaled residue:", p,r,last,e,residue,flush=True)
        if e>=k:
            print("exact witness:", ds, z, flush=True)
            found.add(p)
    if len(found)==2:
        break
```
