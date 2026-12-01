```python
from functools import cache
from fractions import Fraction
from math import comb, factorial

def gamma(f):
    h = list(f)
    for bit in (1, 2, 4, 8, 16):
        for m in range(32):
            if bit & m:
                h[m] -= h[m ^ bit]
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if s.bit_count() == i and not s & (s << 1))
                 for i in range(3))

def mul(f, g):
    a = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            a[i+j] += x*y
    return a

def pairs(q):
    @cache
    def gaussian(n, i):
        if not 0 <= i <= n:
            return 0
        if i in (0, n):
            return 1
        return gaussian(n-1,i-1) + q**i*gaussian(n-1,i)

    @cache
    def flag(d, e, punct, mask):
        r = mask.bit_length()
        if not r:
            return 1
        lo = mask ^ (1 << (r-1))
        value = 0
        for i in range(max(0,r-e), min(r,d)+1):
            h = r-i
            thru = gaussian(d-1,i-1) if punct else 0
            ways = (gaussian(d,i)-thru)*flag(i,h,False,lo)
            if thru and i != 1:
                ways += thru*flag(i,h,True,lo)
            value += comb(e,h)*ways
        return value

    delta = gamma([0 if m < 16 else
                   flag(3,3,False,m^16)
                   - (q*q+q+1)*flag(2,3,False,m^16)
                   - 3*flag(3,2,False,m^16) for m in range(32)])
    assert delta == (-q**3, -22*q**3-15*q*(q+1),
                     -28*q**3-48*q*(q+1)-12)
    row = [gamma([flag(6,j,True,m) for m in range(32)]) for j in range(6)]
    basis = []
    while row:
        basis.append(row[0])
        row = [tuple(y-x for x,y in zip(v,w)) for v,w in zip(row,row[1:])]

    w = []
    for h in range(6):
        f = [120//factorial(h)]
        for t in range(h):
            f = mul(f,[3-t,q**3-t])
        for _ in range(5-h):
            f = mul(f,[1,1])
        w.append(f)
    v0 = [[sum(w[h][d]*basis[h][i] for h in range(6))
           for d in range(6)] for i in range(3)]
    v1 = [[v0[i][d]+q**6*w[3][d]*delta[i] for d in range(6)]
          for i in range(3)]
    out = []
    for v,z in ((v0,v0),(v0,v1),(v1,v1)):
        num = mul(v[1],z[1])
        den = [2*(x+y) for x,y in zip(mul(v[0],z[2]),mul(v[2],z[0]))]
        out.append(list(zip(num,den)))
    return out

# Bound the normalized discriminant uniformly, not just its sign.
# Take the least numerator/denominator coefficient ratio in the
# nonnegative basis s^d binom(q-2,u) of the scaled endpoint pairings.
rows = [pairs(q) for q in range(2,64)]
for p,name in enumerate(("base/base", "base/full", "full/full")):
    bound = None
    positive_den = 0
    for d in range(11):
        col = [row[p][d] for row in rows]
        for u in range(len(rows)):
            n,h = col[0]
            assert n >= 0 and h >= 0
            if u > 60:
                assert n == h == 0
            if h:
                positive_den += 1
                entry = (Fraction(n,h),d,u)
                if bound is None or entry < bound:
                    bound = entry
            col = [(b-a,y-x) for (a,x),(b,y) in zip(col,col[1:])]
    print(name, "positive denominator coefficients", positive_den,
          "exact lower bound and (s degree, difference order)", bound)
```
