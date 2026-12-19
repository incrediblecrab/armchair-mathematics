```python
from fractions import Fraction as F
from functools import cache
from math import gcd

@cache
def N(a, d):
    return abs(a**d - 1)

@cache
def exact(a, d, order):
    # In a cyclic subgroup of size order, gcd(order, N(a,e))
    # elements are fixed by the e-th iterate of x -> x^a.
    return gcd(order, N(a, d)) - sum(
        exact(a, e, order) for e in range(1, d) if d % e == 0
    )

def term(a, d, full=False):
    order = N(a, d) // (3 if full and a == -2 else 1)
    return F(exact(a, d, order), d * order)

def direct(a, d, order):
    seen = bytearray(order)
    total = 0
    for start in range(order):
        if seen[start]:
            continue
        x, length = start, 0
        while not seen[x]:
            seen[x] = 1
            length += 1
            x = a * x % order
        assert x == start and d % length == 0
        if length == d:
            total += length
    return total

for a in (-2, 2):
    for d in range(1, 15):
        orders = {N(a, d)}
        if a == -2:
            orders.add(N(a, d) // 3)
        for order in orders:
            assert direct(a, d, order) == exact(a, d, order)
    print("map", a, "(d, roots, exact-length roots):",
          [(d, N(a, d), exact(a, d, N(a, d))) for d in range(3, 9)])

print("m | unitary open | unitary full-degree addition | binary open | binary full-degree addition")
rows = []
for m in range(2, 65):
    u, b = (sum((term(a, d) for d in range(m + 1, 2*m)), F(0))
            for a in (-2, 2))
    uf, bf = (term(a, 2*m, full=True) for a in (-2, 2))
    rows.append((m, u, uf, b, bf))
    if m <= 5:
        print(m, u, uf, b, bf, sep=" | ")
    assert u + uf > F(89, 325) and b + bf > F(3, 8)
    if m >= 3:
        assert u >= F(3, 10) and b > F(3, 8)

print("minimum (mass,m), 3<=m<=64, unitary open:",
      min((u,m) for m,u,uf,b,bf in rows if m >= 3))
print("minimum (mass,m), 2<=m<=64, binary including full degree:",
      min((b+bf,m) for m,u,uf,b,bf in rows))
print("short-orbit bound bases (d, 5*sum, 2^d-1):",
      [(d, 5*sum(2**i+1 for i in range(1,d//2+1)), 2**d-1)
       for d in (7,8)])
print("4/5 harmonic floors: unitary open at m=4, binary closed at m=3:",
      F(4,5)*sum(F(1,d) for d in range(5,8)),
      F(4,5)*sum(F(1,d) for d in range(4,7)))
```
