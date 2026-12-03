```python
import sympy as s

R = s.symbols('R', positive=True)
c, a, b = s.symbols('c a b', real=True)
f = s.Function('f')(R)  # f(R) = chi(R^2)
ur = a*R*(3*c**2-1)*f
w = -a*R*c*(3*f+R*f.diff(R))  # polar velocity / sin(theta)
v = b*R*f                      # azimuthal velocity / sin(theta)
ar = ur*ur.diff(R) - (1-c**2)*(w*ur.diff(c)+w**2+v**2)/R
sat = (1-c**2)*(ur*w.diff(R) + (w*(c*w-(1-c**2)*w.diff(c))+ur*w-c*v**2)/R)
S = s.Poly(s.expand((R**2*ar).diff(R)/R**2 - sat.diff(c)/R), c)
# -Delta p = S. Extract the forcing of each interior pressure multipole.
for l in range(0, S.degree()+1, 2):
    sl = s.expand(sum(coeff * s.Rational(2*l+1, 2) *
                      s.integrate(c**k*s.legendre(l,c), (c,-1,1))
                      for (k,), coeff in S.terms()))
    print("l =", l, "  a^2:", s.collect(sl.coeff(a,2), f.diff(R,2)),
          "  b^2:", sl.coeff(b,2))
    print("  inside plateau:", sl.subs(f, 1).doit())
```
