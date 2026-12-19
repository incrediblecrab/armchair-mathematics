```python
from fractions import Fraction
from math import comb, factorial, prod
from sympy import factorint

def order_of_x(f):
    # Polynomial coefficients are bits. Since f(0)=1, x is a unit modulo f.
    top = 1 << (f.bit_length() - 1)
    y = 1
    for m in range(1, top):
        y <<= 1
        if y & top:
            y ^= f
        if y == 1:
            return m
    raise AssertionError("unit orbit did not close")

target = Fraction(89, 325)
for d in (5, 6):
    n = 2**d - 1
    size_H = prod(2**d - 2**i for i in range(d))
    primes_H = set(factorint(size_H))
    # Every invertible matrix has a monic minimal polynomial of degree <= d
    # with constant term 1. Conversely, use a companion block plus identity.
    orders = {order_of_x(f) for r in range(1, d + 1)
              for f in range(2**r + 1, 2**(r + 1), 2)}
    lengths = range(n // 2 + 1, n - 1)
    missed = [k for k in lengths if all(m % k for m in orders)]
    proposed = ([16, 17, 19, 22, 23, 26] if d == 5 else
                [k for k in lengths if set(factorint(k)) - primes_H])
    assert set(proposed) <= set(missed)
    print(f"d={d}, n={n}, |H| factorization={factorint(size_H)}, orders={sorted(orders)}")
    for label, ks in (("proposed", proposed), ("all order-obstructed", missed)):
        mass = sum(Fraction(1, k) for k in ks)
        count = sum(comb(n, k) * factorial(k - 1) * (factorial(n - k) // 2)
                    for k in ks)
        assert Fraction(count, factorial(n) // 2) == mass
        print(f"{label}: lengths={ks}, mass={mass}, excess over target={mass - target}")
```
