```python
import sympy as s
x = s.symbols('x', real=True)
f = s.Function('f')(x)
D = lambda h: h.diff(x)
d,e = D(f),D(D(f))
A4 = 2*d*(d+9*f)/35
S4 = 4*(6*f*d-3*f*e+11*d*d+d*e)/35
# k: degree-4 radial coefficient of u_t/R. Y=(D-2)k is insensitive
# to a regular applied quartic pressure. (D+7)Y=G from pressure Poisson.
G = s.expand(-D(D(A4))-5*D(A4)+14*A4+D(S4)+2*S4)
print("35 G =",s.expand(35*G))
v = [f,d,e,D(e)]
# Divide G by (D+7) up to a residual of low differential order.
q = s.symbols('q:4')
Z = sum(a*b for a,b in zip(q, [f*e,d*d,f*d,f*f]))
res = s.Poly(s.expand(35*G-D(Z)-7*Z),*v)
coeffs = [res.coeff_monomial(t) for t in (f*D(e),d*e,f*e,d*d)]
print("elimination equations:",coeffs)
sol = s.solve(coeffs[:3],q[:3],dict=True)[0]
print("local primitive:",s.expand(Z.subs(sol)))
print("residual:",s.factor((35*G-D(Z)-7*Z).subs(sol).subs(q[3],0)))
```

