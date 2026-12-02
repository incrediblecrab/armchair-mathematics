```python
from bisect import bisect_right
from fractions import Fraction
from functools import cache, lru_cache
from math import comb, factorial, prod

one = [bytes([j]) for j in range(128)]
df = [prod(range(1, 2*j + 2, 2)) for j in range(128)]
choose = [[comb(g, h) for h in range(g + 1)] for g in range(22)]

@lru_cache(maxsize=512)
def splits(t):
    # L, R, sum(a-1 for a in L), number of labelled choices
    if not t:
        return ((b'', b'', 0, 1),)
    a = t[0]
    k = bisect_right(t, a)
    return tuple((one[a]*j + L, one[a]*(k-j) + R,
                  j*(a-1) + e, comb(k, j)*w)
                 for L, R, e, w in splits(t[k:]) for j in range(k+1))

@cache
def C(t):
    n = len(t)
    g = (sum(t) - n + 3)//3
    d, tail = t[0], t[1:]
    if n == 1:
        return df[d]  # one-point formula
    if g == 0:
        return (factorial(n-3)*prod(df[a] for a in t)
                // prod(factorial(a) for a in t))
    if d == 1:
        return 3*(2*g - 2 + len(tail))*C(tail)

    total = 0
    j = 0
    while j < len(tail):
        a = tail[j]
        k = bisect_right(tail, a, j)
        b = a+d-1
        if b >= 0:
            rest = tail[:j] + tail[j+1:]
            q = bisect_right(rest, b)
            total += (k-j)*(2*a+1)*C(rest[:q] + one[b] + rest[q:])
        j = k
    if d == 0:
        return total

    for r in range((d-2)//2 + 1):
        s = d-2-r
        total += 12*g*(1 + (r != s))*C(one[r] + one[s] + tail)

    # Anchor one labelled tail mark on the left, absorbing the DVV 1/2.
    anchor = tail[:1]
    for L, R, e, w in splits(tail[1:]):
        z = e + tail[0] + 1
        for r in range((-z) % 3, d-1, 3):
            h = (z+r)//3
            total += (w*choose[g][h]*C(one[r]+anchor+L)
                      * C(one[d-2-r]+R))
    return total

def integral(t):
    g = (sum(t) - len(t) + 3)//3
    return Fraction(C(t), 24**g * factorial(g) * prod(df[a] for a in t))

def v5(x):
    assert x > 0
    k = 0
    while x % 5 == 0:
        x //= 5
        k += 1
    return k

assert integral(bytes([2, 3])) == Fraction(29, 5760)
assert integral(bytes([2, 2, 2])) == Fraction(7, 240)
for i in (3, 1, 2, 4, 5):
    t = one[2]*i + one[7]*(10-2*i) + one[12]*i
    scale = 24**21 * factorial(21) * prod(df[a] for a in t)
    assert len(t) == 10 and sum(t) == 70 and v5(scale) == 24+i
    I = integral(t)
    print("i =", i, "C mod 5^(14+i) =", C(t) % 5**(14+i),
          "v5(C) =", v5(C(t)), "denominator exponent =", v5(I.denominator),
          "I =", I, flush=True)
```
