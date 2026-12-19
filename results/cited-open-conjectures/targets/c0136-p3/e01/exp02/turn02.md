```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, prod
from time import monotonic

start = monotonic()
U = [bytes([i]) for i in range(128)]
F = [factorial(i) for i in range(128)]
H = [prod(range(1, 2*i+2, 2)) for i in range(128)]
memo = {}
two_point_seeds = []

# Z = 2^(4g+n-2) * product (2d_i+1)!! * I.
def scale(g, d):
    return (1 << (4*g + len(d) - 2)) * prod(H[x] for x in d)

def seed(g, d, value):
    z = value * scale(g, d)
    assert z.denominator == 1, (g, d, value, z)
    memo[bytes(d)] = z.numerator

for g in range(1, 24):
    seed(g, (3*g-2,), Fraction(1, 24**g * F[g]))
    for d in range((3*g-1)//2 + 1):
        # Unscaled Dijkgraaf series:
        # exp((x^3+y^3)/24)/(x+y) *
        # sum_k (xy(x+y))^k / (4^k (2k+1)!!).
        c0 = sum((-1)**(d-3*j)*comb(g, j) for j in range(d//3+1))
        value = Fraction(c0, 24**g * F[g])
        for k in range(1, min(g, d)+1):
            t = g-k
            c = sum(comb(t, j)*comb(k-1, d-k-3*j)
                    for j in range(min(t, (d-k)//3)+1)
                    if d-k-3*j < k)
            value += Fraction(c, 24**t * F[t] * 4**k * H[k])
        key = (d, 3*g-1-d)
        seed(g, key, value)
        two_point_seeds.append(bytes(key))

def insert(t, x):
    j = bisect_right(t, x)
    return t[:j] + U[x] + t[j:]

@lru_cache(maxsize=1024)
def submultisets(t):
    if not t:
        return ((b'', b'', 0, 1),)
    x = t[-1]
    m = t.count(x)
    return tuple((l + U[x]*i, r + U[x]*(m-i), w + i*(x-1), c*comb(m,i))
                 for l, r, w, c in submultisets(t[:-m])
                 for i in range(m+1))

def Z(d):
    known = memo.get(d)
    if known is None:
        known = memo[d] = dvv(d)
    return known

def dvv(d):
    n = len(d)
    g, rem = divmod(sum(d) - n + 3, 3)
    assert not rem and g >= 0 and 2*g-2+n > 0
    k, t = d[0], d[1:]
    if g == 0:
        return scale(0, d) * F[n-3] // prod(F[x] for x in d)
    if k == 1:
        return 6*(2*g+n-3)*Z(t)
    z = 0
    i = 0
    while i < len(t):
        x = t[i]
        j = bisect_right(t, x, i+1)
        if k+x >= 1:
            child = insert(t[:i]+t[i+1:], k+x-1)
            z += 2*(j-i)*(2*x+1)*Z(child)
        i = j
    if k >= 2:
        for a in range((k-2)//2+1):
            b = k-2-a
            z += (4 if a == b else 8)*Z(insert(insert(t, b), a))
        # Fix the last labelled mark on the right, then double.
        for l, r, w, c in submultisets(t[:-1]):
            for a in range((-w-2)%3, k-1, 3):
                b = k-2-a
                z += 2*c*Z(insert(l,a))*Z(insert(r+t[-1:],b))
    return z

def integral(d):
    g = (sum(d)-len(d)+3)//3
    return Fraction(Z(d), scale(g,d))

assert integral(bytes((1,1))) == Fraction(1,24)
assert integral(bytes((2,3))) == Fraction(29,5760)
assert integral(bytes((2,2,2))) == Fraction(7,240)
assert integral(bytes((0,0,0,1))) == 1
for d in two_point_seeds:
    if sum(d) <= 14 or d[0] <= 2:
        assert dvv(d) == Z(d), tuple(d)

def partitions(w, low=1):
    if w == 0:
        yield ()
    for x in range(low, w+1):
        for rest in partitions(w-x, x):
            yield (x,)+rest

def vp(x, p):
    assert x > 0
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

for p, g, expected in ((5,10,7), (5,11,22), (7,21,135),
                        (7,22,297), (7,23,627)):
    a = (p*p-1)//2
    hist = Counter()
    best = -1
    maxima = []
    for lam in partitions(3*g-p*p):
        d = bytes(sorted((a,a)+tuple(i+1 for i in lam)))
        assert min(d) >= 2 and sum(d) == 3*g-3+len(d)
        value = integral(d)
        e = vp(value.denominator, p)
        hist[e] += 1
        if e > best:
            best, maxima = e, []
        if e == best:
            maxima.append((tuple(d), value))
        if p == 7 and g == 21 and lam == (1,)*14:
            print("Named candidate:", tuple(d), str(value),
                  "denominator exponent", e, flush=True)
        if e > p:
            print("COUNTEREXAMPLE:", p, g, tuple(d), str(value), e, flush=True)
    assert sum(hist.values()) == expected
    d, value = min(maxima, key=lambda pair: (len(pair[0]), pair[0]))
    unit = p**best * value
    print("p,g =", (p,g), "count =", expected, "histogram =", sorted(hist.items()),
          "maximizer =", d, "I =", str(value), "p^max I mod p =",
          unit.numerator * pow(unit.denominator,-1,p) % p,
          "tied maxima =", len(maxima), "states =", len(memo),
          "seconds =", round(monotonic()-start,1), flush=True)

# Check every closed-form two-point leaf independently by (1-22) at its root.
# All recursive dependencies have strictly smaller 2g-2+n.
for d in two_point_seeds:
    assert dvv(d) == Z(d), tuple(d)
print("All", len(two_point_seeds), "two-point seeds verified by DVV.", flush=True)
```
