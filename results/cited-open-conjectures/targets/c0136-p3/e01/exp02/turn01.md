```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, prod
from time import monotonic

# Z(d) = 2^(4g+n-2) * I(d) * product (2d_i+1)!!.
# In (1-22) the Z multipliers are 2(2d_j+1), 4, and 1
# for a merge, a nonseparating split, and an ordered separating split.
start = monotonic()
G = 23
U = [bytes([i]) for i in range(128)]
F = [factorial(i) for i in range(128)]
H = [prod(range(1, 2*i+2, 2)) for i in range(128)]
memo = {}

def scale(g, d):
    return (1 << (4*g + len(d) - 2)) * prod(H[x] for x in d)

def seed(g, d, integral):
    z = integral * scale(g, d)
    assert z.denominator == 1
    memo[bytes(d)] = z.numerator

for g in range(1, G+1):
    seed(g, (3*g-2,), Fraction(1, 24**g * F[g]))
    for d in range((3*g-1)//2 + 1):
        # [x^d] A_{g,2}(x,1) from (1-6), (1-8).
        c0 = sum((-1)**(d-3*j) * comb(g, j) for j in range(d//3+1))
        value = Fraction(c0, 24**g * F[g])
        for k in range(1, min(g, d)+1):
            t = g-k
            c = sum(comb(t, j)*comb(k-1, d-k-3*j)
                    for j in range(min(t, (d-k)//3)+1)
                    if d-k-3*j < k)
            value += Fraction(c, 2**g * 12**t * F[t] * H[k])
        seed(g, (d, 3*g-1-d), value)

def insert(t, x):
    j = bisect_right(t, x)
    return t[:j] + U[x] + t[j:]

@lru_cache(maxsize=2048)
def submultisets(t):
    # (left, right, sum_left(d_i-1), number of labelled choices)
    if not t:
        return ((b'', b'', 0, 1),)
    x = t[-1]
    m = t.count(x)
    return tuple((l + U[x]*i, r + U[x]*(m-i), w + i*(x-1), c*comb(m,i))
                 for l, r, w, c in submultisets(t[:-m])
                 for i in range(m+1))

def Z(d):
    known = memo.get(d)
    if known is not None:
        return known
    n = len(d)
    g, rem = divmod(sum(d) - n + 3, 3)
    assert not rem and g >= 0 and 2*g-2+n > 0
    k, t = d[0], d[1:]
    if g == 0:
        z = scale(0, d) * F[n-3] // prod(F[x] for x in d)
    elif k == 1:
        z = 6*(2*g+n-3)*Z(t)
    else:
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
            # Left genus is (w+a+2)/3. Right dimension follows.
            for l, r, w, c in submultisets(t[:-1]):
                for a in range((-w-2)%3, k-1, 3):
                    b = k-2-a
                    z += 2*c*Z(insert(l,a))*Z(insert(r+t[-1:],b))
    memo[d] = z
    return z

def integral(d):
    g = (sum(d)-len(d)+3)//3
    return Fraction(Z(d), scale(g,d))

assert integral(bytes((1,1))) == Fraction(1,24)
assert integral(bytes((2,2,2))) == Fraction(7,240)
assert integral(bytes((0,0,0,1))) == 1

def partitions(w, low=1):
    if not w:
        yield ()
    for x in range(low, w+1):
        for rest in partitions(w-x, x):
            yield (x,)+rest

def vp(x, p):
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
            print("Named candidate:", tuple(d), str(value), "denominator exponent", e, flush=True)
        if e > p:
            print("COUNTEREXAMPLE:", p, g, tuple(d), str(value), e, flush=True)
    assert sum(hist.values()) == expected
    d, value = min(maxima, key=lambda pair: (len(pair[0]), pair[0]))
    unit = (p**best * value)
    print("p,g =", (p,g), "count =", expected, "histogram =", sorted(hist.items()),
          "maximizer =", d, "I =", str(value), "p^max I mod p =",
          unit.numerator * pow(unit.denominator,-1,p) % p,
          "states =", len(memo), "seconds =", round(monotonic()-start,1), flush=True)
```
