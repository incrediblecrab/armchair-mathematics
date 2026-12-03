```python
import sympy as s
from fractions import Fraction as F

x = s.symbols("x")
a = [-72*(x*x-1)*(x*x-7)**2*(2*x*x+1),
     24*x*(x*x-1)*(x*x+11)*(2*x*x+13),
     -4*(x*x-1)*(2*x**4+233*x*x-28),
     -6*x*(x*x-1)*(8*x*x-29), -(4*x*x-1)*(x*x-7)]
D = 3*(1-x*x)
power = [s.Integer(1)]
A = [s.Integer(0)]*5
for i in range(5):
    for j, t in enumerate(power):
        A[j] += a[i]*t
    power = [s.expand(D*((s.diff(power[j], x) if j < len(power) else 0)
                         + (power[j-1] if j else 0))) for j in range(len(power)+1)]
A = [s.Poly(t, x, domain=s.ZZ).exquo(s.Poly(x*x-1, x, domain=s.ZZ)) for t in A]
print("ordinary derivative coefficients after division:")
print([s.factor(t.as_expr()) for t in A])

# Only the first two terms of monic R matter at degrees 5 and 3.
f = 1/x + s.Rational(38,91)/x**3
v = s.expand(sum(t.as_expr()*s.diff(f,x,j) for j,t in enumerate(A)))
print("coefficients at degrees 5,3 =", v.coeff(x,5), s.factorint(v.coeff(x,3)))
print("family primes at which the degree-3 coefficient vanishes =",
      [p for p in s.factorint(s.numer(v.coeff(x,3))) if p % 6 == 5])

# Independently construct R as an exact reduced rational function over F_p,
# apply the operator, and cancel again before counting poles and zero orders.
for p in (5,11,17,23,29,41):
    n, m = (p-1)//2, (p-2)//3
    P = lambda t: s.Poly(t, x, modulus=p)
    X = P(x)
    rows = [P(1), X]
    for r in range(1,m+1):
        rows.append(((2*r+1)*X*rows[-1]-r*rows[-2])*pow(r+1,-1,p))
    G = (rows[m-1]*rows[m]*rows[m+1]).monic()
    B = X**(p-1)+P(1)
    g = G.gcd(B)
    N, B = G.exquo(g), B.exquo(g)
    assert B.degree() % 2 == 0
    U = B.degree()//2
    W = P(0)
    for j, t in enumerate(A):
        W += P(t.as_expr())*N*B**(4-j)
        N = N.diff()*B-(j+1)*N*B.diff()
    E = B**5
    g = W.gcd(E)
    W, E = W.exquo(g), E.exquo(g)
    assert not W.is_zero
    ord0 = min(mon[0] for mon, _ in W.terms())
    assert E.eval(0) != 0 and ord0 >= p
    degree_at_infinity = W.degree()-E.degree()
    assert degree_at_infinity <= 3 and E.degree() <= 10*U
    print("(p,U,ord_0(LR),deg numerator - deg denominator,total finite pole order) =",
          (p,U,ord0,degree_at_infinity,E.degree()))
```
