```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
import sympy as sp

q = 3
x = sp.symbols("x")

def monics(d):
    return [c + (1,) for c in product(range(q), repeat=d) if c[0]]

def multiply(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return tuple(a % q for a in h)

def irreducible(f):
    return sp.Poly.from_list(list(reversed(f)), x, modulus=q).is_irreducible

def gl(n):
    return prod(q**n - q**i for i in range(n))

# Characteristic polynomials of every possible invertible complement matrix.
comps = {1: Counter(), 2: Counter()}
for a in range(1, q):
    comps[1][((-a) % q, 1)] += 1
for a, b, c, d in product(range(q), repeat=4):
    det = (a*d - b*c) % q
    if det:
        comps[2][(det, (-a-d) % q, 1)] += 1

cubics = monics(3)
termwise = {multiply(f, g) for f in cubics for g in cubics}
sl = gl(6) // (q-1)
psl = sl // gcd(6, q-1)
subtotal = 0
for d in (5, 4):
    m = 6-d
    irr = [f for f in monics(d) if irreducible(f)]
    selected = [f for f in irr if d == 5 or any(f[1::2])]
    splits = gl(6) // (gl(d) * gl(m))
    block_class_size = gl(d) // (q**d-1)
    count = 0
    for f in selected:
        per_f = 0
        for g, multiplicity in comps[m].items():
            h = multiply(f, g)
            if h[0] != 1:  # In dimension six the constant coefficient is det.
                continue
            assert h not in termwise and any(h[1::2])
            per_f += splits * block_class_size * multiplicity
        assert Fraction(per_f, sl) == Fraction(1, q**d-1)
        count += per_f
    subtotal += count
    print("q=3 degree, irreducibles, selected, SL matrices, mass:",
          d, len(irr), len(selected), count, Fraction(count, sl))

threshold = Fraction(89, 325)
print("q=3 PSL certified / group order:", subtotal // gcd(6, q-1), "/", psl)
print("q=3 subtotal, margin:", Fraction(subtotal, sl), Fraction(subtotal, sl)-threshold)

Q = sp.symbols("Q", positive=True)
n5 = (Q**5-Q)/5
n4 = (Q**4-Q**2)/4 - (Q**2-1)/4
S = n5/(Q**5-1) + n4/(Q**4-1)
deficit = 1/(5*(1+Q+Q**2+Q**3+Q**4)) + 1/(2*(Q**2+1))
assert sp.cancel(sp.Rational(9,20) - S - deficit) == 0
assert S.subs(Q, 3) == sp.Rational(subtotal, sl)
print("q=27 subtotal:", S.subs(Q, 27))
print("exact deficit below 9/20:", deficit)
```
