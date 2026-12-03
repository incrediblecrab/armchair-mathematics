```python
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def splits(c):
    rows = []
    for a in product(*(range(k + 1) for k in c)):
        i = sum(a)
        if 0 < i < sum(c):
            b = tuple(k - j for k, j in zip(c, a))
            labels = prod(comb(k, j) for k, j in zip(c, a))
            rows.append((a, b, i, labels))
    return rows

@cache
def B(g, c):
    # B = 12^g * 2^(n-1) * r! * S^2 * F; both recursion terms are integral.
    n = sum(c)
    S = sum(w * k for w, k in enumerate(c, 1))
    r = 2*g + n - 1
    if r == 0:
        return 1
    unary = (r - 1) * S**3 * B(g - 1, c) if g else 0
    binary = sum(labels * comb(r - 1, 2*h + i - 1) * B(h, a) * B(g - h, b)
                 for a, b, i, labels in splits(c) for h in range(g + 1))
    return unary + S * binary

def F(g, c):
    n = sum(c)
    S = sum(w * k for w, k in enumerate(c, 1))
    return Fraction(B(g, c), 12**g * 2**(n - 1) * factorial(2*g + n - 1) * S**2)

def vp(z, p):
    assert z > 0
    v = 0
    while z % p == 0:
        z //= p
        v += 1
    return v

assert F(0, (2, 1, 1)) == 7                    # F_{0,4} = S
assert F(3, (0, 1, 0)) == Fraction(2**7, 24**3 * factorial(3))
assert F(1, (1, 1, 0)) == Fraction(7, 24)      # (x^2 + xy + y^2)/24

for g, c, p in [(10, (3, 3, 0), 5), (20, (4, 4, 3), 5), (21, (3, 3, 2), 7)]:
    n = sum(c)
    r = 2*g + n - 1
    q = 2*g // (p - 1)
    f = F(g, c)
    v = vp(f.numerator, p) - vp(f.denominator, p)
    modulus = p**(vp(factorial(r), p) - q)
    scale = 12**g * 2**(n - 1)
    residue = B(g, c) * pow(scale, -1, modulus) % modulus
    assert (residue != 0) == (v < -q)
    print(f"(g,n,p)={(g,n,p)}, multiplicities={c}, F={f}")
    print(f"v_p(F)={v}, excess threshold={-q}, A mod {modulus}={residue}, hit={v < -q}")
```
