```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

def norm(g, D):
    return 24**g * factorial(g) * prod(map(odd, D))

@cache
def N(g, D):
    # N = norm(g,D) times the integral; D is sorted.
    n = len(D)
    assert g >= 0 and 2*g - 2 + n > 0 and sum(D) == 3*g - 3 + n
    if g == 0:
        a = factorial(n-3) * prod(map(odd, D))
        b = prod(map(factorial, D))
        assert a % b == 0
        return a // b
    if n == 1:
        return odd(D[0])
    if D[0] == 1:
        return 3 * (2*g - 3 + n) * N(g, D[1:])
    return sum(value for _, value in terms(g, D))

def terms(g, D):
    q, tail = D[0], D[1:]
    for d, m in Counter(tail).items():
        if q + d == 0:
            continue
        i = tail.index(d)
        child = tuple(sorted(tail[:i] + tail[i+1:] + (q+d-1,)))
        yield ("merge", d), m * (2*d+1) * N(g, child)
    if q < 2:
        return

    # Keep one specified tail label on the right, removing the DVV
    # factor 1/2 for separating terms. The r,s sum remains ordered.
    groups = tuple(Counter(tail[:-1]).items())
    for r in range(q-1):
        s = q-2-r
        yield ("handle", r, s), 12*g * N(g-1, tuple(sorted((r,s) + tail)))
        for take in product(*(range(m+1) for d, m in groups)):
            left = tuple(d for (d,m),k in zip(groups,take) for _ in range(k))
            h, rem = divmod(r + 2 + sum(d-1 for d in left), 3)
            if rem or not 0 <= h <= g:
                continue
            right = tuple(d for (d,m),k in zip(groups,take) for _ in range(m-k)) + tail[-1:]
            ways = prod(comb(m,k) for (_,m),k in zip(groups,take))
            a = N(h, tuple(sorted((r,) + left)))
            b = N(g-h, tuple(sorted((s,) + right)))
            yield ("split", h, r, left), ways * comb(g,h) * a * b

def integral(g, D):
    D = tuple(sorted(D))
    return Fraction(N(g, D), norm(g, D))

def residue(x, power, modulus):
    y = 5**power * x
    assert y.denominator % 5, (power, x)
    return y.numerator * pow(y.denominator, -1, modulus) % modulus

def v5(x):
    def order(n):
        k = 0
        while n % 5 == 0:
            n //= 5
            k += 1
        return k
    return order(x.numerator) - order(x.denominator) if x else float("inf")

D = (2,)*12 + (4,52)
I = integral(23, D)
A = integral(2, (0,2,4))
B = integral(21, (0,) + (2,)*10 + (52,))
S = Fraction(11,15) * A * B
pieces = {key: Fraction(z, norm(23,D)) for key,z in terms(23,D)}
assert sum(pieces.values()) == I
assert pieces["split", 2, 0, (2,4)] == S
print("I =", I)
print("v5(I) =", v5(I), "; 5^13 I mod 25 =", residue(I,13,25))
print("A =", A, "; 5^10 B mod 5 =", residue(B,10,5))
for name, x in [("specified split", S), ("all other terms", I-S)]:
    print(name, ": v5 =", v5(x), "; 5^13 times term mod 25 =", residue(x,13,25))
print("Individual grouped DVV terms with v5 < -11:")
for key, x in pieces.items():
    if v5(x) < -11:
        print(key, "v5 =", v5(x), "leading unit mod 5 =", residue(x,-v5(x),5))
```
