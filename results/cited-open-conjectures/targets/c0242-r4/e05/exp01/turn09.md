```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from collections import Counter
from time import monotonic
from sympy import factorint, prevprime, isprime

# Test entire translated-prime families h=p+t, not just finite samples.
# In a minimal signature order the offsets r=h-j increasingly. Previous
# residual bounds imply at most one r>=.9h, and for h>=2^36 all r<.99h.
def barriers(H, us):
    cost = F(0)
    for u in us:
        assert F(4,3)*u*u > cost + F(3,H)
        b = 0
        while 2**b < 3*(1+u)/u:
            b += 1
        cost += b*u

H0, H1 = 150000, 2**36
barriers(H0, [F(1,256), F(1,5), F(9,10)])
barriers(H1, [F(1,131072), F(1,80), F(3,10), F(99,100)])
a = H0
cover = 0
while a < H1:
    q = int(prevprime(199*a//100+1))
    b = min(H1-1, (10*q-1)//19)
    assert a <= b and 19*b < 10*q and 100*q <= 199*a and isprime(q)
    a = b+1
    cover += 1
print("Intervals covering 150000 <= h < 2^36 with 1.9h < q <= 1.99h:", cover)

# If a selected j<=h/100, this q sees it but sees neither the center nor
# any other selected j: all others have j>h/10>2h-q. Thus no minimal
# signature uses j<=h/100, for ANY h>=150000 by the two ranges above.
#
# For p=h-t prime, 2t<=h/100, Lucas now sees only the offsets 1<=r<=t.
# Their reduced equation is 2 sum s_r C(2t,t-r) = C(2t,t) (mod p).
# There must be a term OUTSIDE this band when 8t^2<h+1: otherwise
# |sum s_r B_h(r)-sum s_r| <= 4t^2/(h+1) < 1/2 by the product bound.
# Hence at most THREE sites are visible, even though we allow FOUR in all.
@lru_cache(maxsize=4096)
def row(t):
    return tuple(comb(2*t,t-r) for r in range(t+1))

@lru_cache(maxsize=100000)
def factors(e):
    fs = factorint(e)
    assert prod(int(p)**int(a) for p,a in fs.items()) == e
    assert all(int(p)<2**64 and isprime(p) for p in fs)
    return tuple(int(p) for p in fs)

def exceptions(t):
    w = row(t)
    errors = {w[0]//2}
    for size in (1,2,3):
        for terms in combinations(w[1:],size):
            for signs in product((-1,1), repeat=size):
                errors.add(abs(w[0]//2-sum(x*y for x,y in zip(terms,signs))))
    assert 0 not in errors
    # Every p above the census boundary which could work divides an error.
    return {p+t for e in errors if e+t>H0 for p in factors(e) if p+t>H0}

@lru_cache(maxsize=80000)
def bridge(h):
    ps = []
    p = h+1
    for _ in range(8):
        p = int(prevprime(p))
        assert p<2**64 and isprime(p)
        ps.append(p)
        T = h-p
        assert 200*T <= h
        mod = prod(ps)
        w = [0]*T
        target = 0
        for v in ps:
            t = h-v
            b = row(t)
            E = mod//v * pow(mod//v, -1, v)
            target += E*b[0]
            for i,x in enumerate(b[1:]):
                w[i] += E*(2*x % v)
        target %= mod
        z = list({0} | {s*x%mod for x in w for s in (-1,1)})
        pairs = {(x+y)%mod for i,x in enumerate(z) for y in z[:i+1]}
        left = z if 8*T*T < h+1 else pairs
        if not any((target-x)%mod in pairs for x in left):
            return len(ps)
    return 0

start = monotonic()
done = []
for t in range(5,25):
    assert 200*t <= H0 and 8*t*t < H0+1
    exc = exceptions(t)
    result = Counter(bridge(h) for h in exc)
    unclosed = sorted(h for h in exc if not bridge(h))
    print("t",t,"finite exceptional rows",len(exc),"max h",max(exc,default=None),
          "bridge prime counts",dict(sorted(result.items())),
          "unresolved",unclosed[:20],"seconds",round(monotonic()-start,1),flush=True)
    if not unclosed:
        done.append(t)
    if monotonic()-start > 210:
        break
print("No <=4-site signature for ANY h=p+t>=5, p prime, for these shifts:",done)
```
