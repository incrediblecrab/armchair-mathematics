```python
from fractions import Fraction as F
from math import comb, factorial
import sympy as sp

# Check the three interior parameters below h=64 directly, independently
# of the layer recurrence, against the uniform ratio bound sought below.
for m in (2, 3, 4):
    n, k = 15*m*m + 1, 15*m + 1
    f = [factorial(i) for i in range(n+1)]
    def bounds(j):
        u = sum((-1)**i * comb(2*(j+i)-1, i) *
                (comb(n, j+i)**2 * f[n-j-i]) for i in range(n-j+1))
        v = sum(f[n]**2 // (f[a]**2 * f[b]**2 * f[n-a-b])
                for a in range(j+1, n-j)
                for b in range(j+1, n-a+1))
        return max(0, u-v), u
    (lm, um), (lc, uc), (lp, up) = map(bounds, (k-1, k, k+1))
    ratio = F(lc**2, um*up)
    assert ratio > F((100*k-1)**2, 10000*k*(k-1))
    print("m, floor(10^8 * certified ratio excess):", m, int(10**8*(ratio-1)))

# For every remaining m write m=5+x. Certify the scalar inequalities
# in the proof of (3.18) with M=n-1 bounding recurrence indices, not n.
x = sp.symbols("x", nonnegative=True)
h = 15*(5+x)
k = h+1
M = h**2/15
n = M+1
r = n-k
q = sp.Rational(4, 15)
delta = 4/h**2 + 32*M/h**3

def positive(expr):
    a, b = sp.fraction(sp.cancel(expr))
    for p in (a, b):
        coeffs = sp.Poly(p, x).all_coeffs()
        assert all(c >= 0 for c in coeffs) and coeffs[-1] > 0, (a, b)

positive(M-(r+1))                       # j <= r+1 <= M
positive(h*(h+1)-4*M)                    # R_j >= (n-j)/2 by induction
positive(2-(1+2/(h+1)+8*M/h**2))         # D_j <= 2 by induction
assert sp.cancel(4*M/h**2-q) == 0
H_gap = 1/(h+1) - delta*q*(2-q)/(2*(1-q)**2)
positive(H_gap)
print("H increment slack numerator, denominator 1815*h^2*(h+1):",
      sp.expand(sp.cancel(H_gap*1815*h**2*(h+1))))

# In the hook-error bound, sum_j 2j/(n-j)^2 <= 2M/h. Thus the
# exponential cost is exp(60M/(13h)); the factorial factors still use n.
positive(k**2-15*n)
assert sp.cancel(60*M/(13*h)-4*h/13) == 0
assert sum(F(2**i, factorial(i)) for i in range(5)) + F(2**5, factorial(5))/(1-F(2,6)) < 8
# exp(4/13) < 1/(1-4/13) = 13/9.
tail_base = F(8,15)*F(13,9)
prefactor = F(4,15**3)*F(8,15)
k0 = 76
base_check = 100*prefactor*k0**3*tail_base**k0
step_check = tail_base*F(k0+1,k0)**3
assert base_check < 1 and step_check < 1
print("100*k times hook-error majorant: base < 1, decreasing for k >= 76;",
      "geometric base =", tail_base, "step at 76 =", step_check)
margin = (1-1/(100*k))**2 * k/(k-1) - 1
positive(margin)
assert sp.cancel(margin-(9800*k+1)/(10000*k*(k-1))) == 0
print("uniform certified ratio excess > (9800*k+1)/(10000*k*(k-1)) > 0")
```
