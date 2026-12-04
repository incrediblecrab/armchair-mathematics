```python
import sympy as sp

# Normalized Euler–Maclaurin remainder after the B_2 term:
# 12(s-1) zeta(s) / ((s+2)(s+3)) = 1 + H(s),
# |H(s)| <= |(s-1)s(s+1)| / ((Re(s)+1) |(s+2)(s+3)|).
# On |w|=r, x=Re(w), the squared upper bound is num/den.
# For fixed x it increases with Im(w)^2 when x<1.  Re(S(w))<=1
# implies x<=2*r^2-1.  Test positivity of den-num on the whole cap.
x = sp.symbols("x")
for r in map(sp.Rational, ["4/5", "7/8", "9/10", "10/11", "11/12", "19/20"]):
    t = r*r
    num = (1+4*x+4*t)*(4+4*x+t)*(1-2*x+t)
    den = (1-x)**2*(16-8*x+t)*(25-20*x+4*t)
    f = sp.Poly(den-num, x)
    for label, hi in [("full", r), ("cap", 2*t-1)]:
        roots = f.count_roots(-r, hi)
        lo_val, hi_val = f.eval(-r), f.eval(hi)
        print(r, label, "roots", roots, "endpoint signs",
              sp.sign(lo_val), sp.sign(hi_val),
              "strictly contractive", roots == 0 and lo_val > 0 and hi_val > 0)
```
