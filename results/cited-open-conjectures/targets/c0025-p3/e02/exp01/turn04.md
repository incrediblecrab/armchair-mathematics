```python
import sympy as sp

q, r, a, t = sp.symbols("q r a t", positive=True)
h = q**2 + 1
b = [q + 1 - r, q + 1 + r]
k = [q**2 + q + 1 - r*(q + 1), q**2 + q + 1 + r*(q + 1)]

# (Twisted Weyl class size, torus order, number in the Levi union B).
rows = [
    (72, (q-1)**2, (q-1)**2),
    (288, q**2-1, q-1),
    (144, (q-1)*b[0], (q-1)*b[0]),
    (96, k[0], 1),
    (144, (q-1)*b[1], (q-1)*b[1]),
    (192, q**2-q+1, 1),
    (12, b[0]**2, 6*b[0]-5),
    (72, h, 2*q+1),
    (96, k[1], 1),
    (24, (q+1)**2, 1),
    (12, b[1]**2, 6*b[1]-5),
]
assert sum(w for w, _, _ in rows) == 1152
weyl_sum = sum(w*(n-hit)/n for w, n, hit in rows)/1152

# Pair the conjugate factors involving sqrt(2q) to obtain a rational
# function in q. Check the identity, not just its sampled values.
deficits = [
    (12*q+13)/(48*(q+1)**2),
    (q**4+1)/(3*(q**4-q**2+1)*(q**2-q+1)),
    (3*q**3+q**2-2*q+1)/(12*(q**2+1)**2),
]
delta = sp.Rational(11,16) - sum(deficits)
assert sp.cancel((weyl_sum-delta).subs({q:2*a**2, r:2*a})) == 0
assert sp.limit(delta, q, sp.oo) == sp.Rational(11,16)

# Exact positivity certificates on q >= 8: after q = 8+t each
# numerator and denominator of -deficit'(q) has positive coefficients.
for i, f in enumerate(deficits, 1):
    num, den = sp.cancel(-sp.diff(f, q).subs(q, 8+t)).as_numer_denom()
    if den.subs(t, 0) < 0:
        num, den = -num, -den
    num, den = sp.Poly(num, t), sp.Poly(den, t)
    assert min(num.all_coeffs()) > 0 and min(den.all_coeffs()) > 0
    print("decreasing deficit", i, "shifted derivative numerator coefficients",
          num.all_coeffs(), "denominator:", sp.factor(den.as_expr()))

for Q in (8, 32, 128):
    G = Q**12*(Q**6+1)*(Q**4-1)*(Q**3+1)*(Q-1)
    degree = (Q+1)*(Q**3+1)*(Q**6+1)
    d = delta.subs(q, Q)
    D = d*G
    assert D.is_Integer and 325*D-89*G > 0
    print("q", Q, "degree", degree, "|G|", G, "D", D, "delta", d,
          "325D-89|G|", 325*D-89*G)
print("family minimum for q>=8:", delta.subs(q, 8),
      "excess over target:", delta.subs(q, 8)-sp.Rational(89,325))
```
