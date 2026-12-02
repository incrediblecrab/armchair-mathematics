```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

# A(D) = 24^g g! * prod((2d+1)!! for d in D) * <tau_D>_g.
df = [prod(range(1, 2*d + 2, 2)) for d in range(90)]

def key(ds):
    return tuple(sorted(ds))

@cache
def A(D):
    n = len(D)
    g, rem = divmod(sum(D) - n + 3, 3)
    assert rem == 0 and g >= 0 and 2*g - 2 + n > 0
    if g == 0:
        return factorial(n-3) * prod(df[d] for d in D) // prod(factorial(d) for d in D)
    if n == 1:
        return df[D[0]]
    return step(g, D[0], D[1:])

def step(g, d, R):
    if d == 1:
        return 3 * (2*g - 2 + len(R)) * A(R)

    total = 0
    for j, mult in Counter(R).items():
        if j + d >= 1:
            i = R.index(j)
            total += mult * (2*j+1) * A(key(R[:i] + R[i+1:] + (j+d-1,)))
    if d < 2:
        return total

    for r in range((d-2)//2 + 1):
        s = d-2-r
        total += 12*g * (1 if r == s else 2) * A(key(R + (r,s)))

    # Fix the last labeled mark on the right, removing DVV's factor 1/2.
    groups = tuple(Counter(R[:-1]).items())
    for counts in product(*(range(m+1) for _, m in groups)):
        L = tuple(x for (x,m), k in zip(groups, counts) for _ in range(k))
        H = tuple(x for (x,m), k in zip(groups, counts) for _ in range(m-k)) + (R[-1],)
        ways = prod(comb(m,k) for (_,m), k in zip(groups, counts))
        offset = 2 + sum(L) - len(L)
        for r in range((-offset) % 3, d-1, 3):
            h = (offset+r)//3
            if 0 <= h <= g:
                s = d-2-r
                total += ways * comb(g,h) * A(key(L+(r,))) * A(key(H+(s,)))
    return total

def unscale(a, D):
    return Fraction(a, 24**25 * factorial(25) * prod(df[d] for d in D))

def v5(n):
    assert n
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v

def valuation(q):
    return v5(q.numerator) - v5(q.denominator)

def residue(q, modulus):
    return q.numerator * pow(q.denominator, -1, modulus) % modulus

Wmarks = (2,)*12 + (61,)
R = (2,)*12 + (50,)
Jmarks = key(R+(12,))
W = unscale(A(Wmarks), Wmarks)
J = unscale(step(25, 12, R), Jmarks)
assert J == unscale(A(Jmarks), Jmarks)  # Independent choice of DVV pivot.
C = Fraction(df[61], df[49]*df[12])

for name, q in (("W", W), ("J", J)):
    print(name, "=", q, "  v5 =", valuation(q))
print("5^12 W mod 5 =", residue(5**12 * W, 5))
for name, q in (("C*W", C*W), ("J-C*W", J-C*W), ("J", J)):
    print("5^14 *", name, "mod 25 =", residue(5**14 * q, 25))
```
