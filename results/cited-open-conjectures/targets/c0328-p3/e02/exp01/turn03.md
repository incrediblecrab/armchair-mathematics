```python
import sympy as S

# Verify the recurrences for every width z, treating x=q**z as an indeterminate.
q, x = S.symbols("q x", nonzero=True)
def G(r, X):
    return S.prod((1-X*q**h)/(1-q**h) for h in range(1, r+1))

for a in (2, 3):
    shift = a*(a-1)
    removed = (1-q)*(G(a, x) - q**shift*G(a, x*q**(-2*(a-1))))
    expected = 1-q*x**a
    if a == 3:
        expected += q**2*(1-x/q)*(1-x**2/q)/(1-q)
    residue = S.cancel(removed - expected)
    assert residue == 0
    print("a =", a, "symbolic first-difference recurrence residual:", residue)

# KOH on the large rectangle (a*t,w). Match the terminal Gaussian exactly.
i, j, t, w = S.symbols("i j t w", integer=True)
for a in (2, 3):
    last_width = t*(w+2)-2*a*t   # partition (a^t), only drop at t
    assert S.expand(last_width - (t*w-2*(a-1)*t)) == 0
    length = i + a*(t-i)         # partition (a^i,1^(a*(t-i))), i<t
    A = i*(w+2)-2*a*i
    C = length*(w+2)-2*a*t
    shift = a*(a-1)*i
    assert S.expand(2*shift + (a-1)*A + C - a*t*w) == 0
    print("a =", a, "terminal width:", S.factor(last_width),
          "singleton first difference supplied at k =", shift)

# The remaining demand for a=3 is one at each k in [6*i+2, t*w+2*i].
# For lambda=(3^i,2^j,1^(3*(t-i)-2*j)), its three q-integer factors
# have degrees A,B,C; the factor at i=0 is interpreted as 1.
A = i*(w+2)-6*i
B = (i+j)*(w+2)-2*(3*i+2*j)
C = (3*t-2*i-j)*(w+2)-6*t
lo = 6*i+2*j
hi = lo+B
assert S.expand(2*lo + A+B+C - 3*t*w) == 0
assert S.expand(C-B - w*(3*(t-i)-2*j)) == 0
assert S.expand(hi.subs(j,t-i) - (t*w+2*i)) == 0
assert S.expand(lo.subs(j,1) - (6*i+2)) == 0

# Certify C>=B>=2 and A>=0 on the entire parameter cone, not a sample:
# w=4+u, j=1+v, t=i+j+h, with i,u,v,h independently nonnegative.
u, v, h = S.symbols("u v h", nonnegative=True)
def on_cone(expr):
    return S.Poly(expr.subs(t,i+j+h).subs({j:1+v,w:4+u}), i,u,v,h)
for name, expr in [("A", A), ("B-2", B-2), ("C-B", C-B)]:
    cert = on_cone(expr)
    assert all(c >= 0 for c in cert.coeffs())
    print(name, "=", cert.as_expr())
print("Covered first-difference interval:", lo.subs(j,1), "through",
      S.expand(hi.subs(j,t-i)), "; no gaps since consecutive starts differ by 2.")
```
