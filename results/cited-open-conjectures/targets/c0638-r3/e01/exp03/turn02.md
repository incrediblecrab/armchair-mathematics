```python
from sympy import Poly, Rational as Q, cancel, symbols

# Certify the untested tail m >= 5 without substituting U for an exact mass.
x = symbols("x")
m = 5 + x
n, k = 15*m*m + 1, 15*m + 1
h, r = k - 1, n - k

def positive(label, expr):
    num, den = cancel(expr).as_numer_denom()
    polys = [Poly(p, x) for p in (num, den)]
    assert all(p.eval(0) > 0 and all(c >= 0 for c in p.all_coeffs())
               for p in polys), label
    print(label, ": numerator coefficients, constant first =",
          list(reversed(polys[0].all_coeffs())))

# The Charlier ratio induction only runs through j = r+1, not through n.
positive("h > 64", h - 64)
positive("15(r+1) < h^2", h*h - 15*(r+1))
positive("D_j induction slack", 1 - 2/(h+1) - Q(8,15))
q = Q(4,15)
delta_t = 4/h**2 + Q(32,15)/h
H_jump = delta_t*q*(2-q)/(2*(1-q)**2)
positive("H increment < 1/(h+1)", 1/(h+1) - H_jump)

# These are the two size comparisons needed in the surplus estimate
# after the Charlier ratio bounds have been established.
positive("15n < k^2", k*k - 15*n)
positive("15n < kh", k*h - 15*n)

# Rational majorant for Q/U_r from the hook estimate in Lemma 3.8:
# (32 k^2/50625)(104/135)^k < (k^2/1500)(4/5)^k < 1/(100k).
assert Q(32,50625) < Q(1,1500) and Q(104,135) < Q(4,5)
tail64 = 64**3 * Q(4,5)**64
next_ratio = Q(4,5) * Q(65,64)**3
assert tail64 < 15 and next_ratio < 1
print("floor(10^6 * 64^3 * (4/5)^64) =", (10**6 * tail64).floor())
print("upper bound on successive tail ratio =", next_ratio)

positive("strict exact-mass ratio margin",
         (1 - 1/(100*k))**2 * k/(k-1) - 1)
```
