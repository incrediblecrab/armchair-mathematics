```python
import sympy as s
from fractions import Fraction

z, q, y = s.symbols("z q y")
Q = 2*z**2
a, b = Q+1-2*z, Q+1+2*z
c, d = Q**2+Q+1-2*z*(Q+1), Q**2+Q+1+2*z*(Q+1)

# (twisted class size, torus order, number outside the Levi union)
rows = [
    (72, (Q-1)**2, 0),
    (288, (Q-1)*(Q+1), Q*(Q-1)),
    (144, (Q-1)*a, 0),
    (96, c, 2*z*(z-1)*(Q+1)),
    (144, (Q-1)*b, 0),
    (192, Q**2-Q+1, Q*(Q-1)),
    (12, a**2, 4*z*(z-2)*(z-1)*(z+1)),
    (72, a*b, 4*z**2*(z-1)*(z+1)),
    (96, d, 2*z*(z+1)*(Q+1)),
    (24, (Q+1)**2, 4*z**2*(z**2+1)),
    (12, b**2, 4*z*(z-1)*(z+1)*(z+2)),
]
assert sum(m for m,_,_ in rows) == 1152
torus_sum = sum(m*n/t for m,t,n in rows)/1152

# Pair the conjugate expressions in z to eliminate all square roots.
deficits = [
    (12*q+13)/(48*(q+1)**2),
    (q**4+1)/(3*(q**4-q**2+1)*(q**2-q+1)),
    (3*q**3+q**2-2*q+1)/(12*(q**2+1)**2),
]
delta = s.Rational(11,16)-sum(deficits)
assert s.cancel(torus_sum-delta.subs(q,Q)) == 0
for f in deficits:
    num, den = s.fraction(s.factor(-s.diff(f,q)))
    if den.subs(q,8) < 0:
        num, den = -num, -den
    coeffs = [s.Poly(p.subs(q,8+y),y).all_coeffs() for p in (num,den)]
    assert all(min(C) > 0 for C in coeffs)
    print("deficit:",f,"min coefficients of -derivative numerator/denominator at q=8+y:",
          *(min(C) for C in coeffs))
print("minimum for q>=8:",delta.subs(q,8),"gap:",delta.subs(q,8)-s.Rational(89,325))
print("limit:",s.limit(delta,q,s.oo))

G = 17971200
centralizers = {"3A":108,"6A":12,"12A":12,"12B":12,"13A":13,"13B":13}
D = sum(G//c for c in centralizers.values())
hist = {1:4864,3:2160,5:1024,7:1120,15:800,27:180,91:91,1755:1}
assert D == G-1755*sum(Fraction(m,f) for f,m in hist.items())
print("Tits zero classes:",list(centralizers),"D:",D,"delta:",Fraction(D,G),
      "gap:",Fraction(D,G)-Fraction(89,325))
```
