```python
from itertools import product
from math import gcd
from sympy import Poly, cyclotomic_poly, symbols

# The largest odd autocorrelation lag fixes the first odd coefficient at s.
# All odd-coefficient pairs span at most D-s < D-1, so lag D-1 is
# -2 times the coefficient at D-1. Thus H has support 0,s,u,D-1,D.
# Write g=D-1-s (even), k=u-s, and t=[x^(D-1)]N.
# The reference coefficients on s,s+1,D-1,D are -t,1,t,1.
for t in (1, -1):
    for gap_two, left, right in (
        (True, True, True),     # g=2: k=1=g-1
        (False, True, False),   # g>=4: k=1
        (False, False, False),  # g>=4: 1<k<g-1
        (False, False, True),   # g>=4: k=g-1
    ):
        matches = []
        for a, b, c in product((-1, 1), repeat=3):
            for parity in (0, 1):  # u mod 2
                if (left or right) and parity:
                    continue
                if -2*c != -2*t:  # lag D-1
                    continue
                if -2 + a + b + c + 1 != 0:  # H(1)
                    continue
                if -2 - a + (-1)**parity*b - c + 1 != 0:  # H(-1)
                    continue
                lag1_H = a*b*left + b*c*right + c
                lag1_N = (-t)*1 + t*gap_two + t
                if lag1_H == lag1_N:
                    matches.append((a, b, c, parity, "N" if left and (a,b,c)==(-t,1,t) else "different"))
        print(f"t={t:+}, g=2:{gap_two}, k=1:{left}, k=g-1:{right} -> {matches}")

# Independent exact factorizations, including a gap-14 case with
# nontrivial cyclotomic stripping and both orientations.
x = symbols("x")
for p, q in ((17,3), (3,17), (19,5), (5,19), (97,83), (83,97)):
    S = Poly(cyclotomic_poly(p,x) + cyclotomic_poly(2*q,x), x, domain="ZZ")
    N = Poly(x**(p+1) + x**p + x**(q+1) - x**q - 2, x, domain="ZZ")
    h = gcd(abs(p-q), q+1)
    assert S * Poly(x*x-1,x) == N
    unit, factors = S.factor_list()
    cyclo, rest = Poly(1,x), []
    for f, m in factors:
        if f.is_cyclotomic:
            cyclo *= f**m
        else:
            rest.extend([f]*m)
    assert cyclo * Poly(x*x-1,x) == Poly(x**h-1,x)
    assert unit == 1 and len(rest) == 1 and rest[0] * Poly(x**h-1,x) == N
    print((p,q), "h =", h, "factor degrees (degree,multiplicity,cyclotomic) =",
          [(f.degree(),m,f.is_cyclotomic) for f,m in factors])
```
