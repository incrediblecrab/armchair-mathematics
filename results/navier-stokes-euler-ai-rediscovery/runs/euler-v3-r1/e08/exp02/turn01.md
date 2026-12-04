```python
import sympy as s
m = s.symbols('m')
rho = s.symbols('rho', real=True)
f, g = (s.Function(k)(rho) for k in ('f','g'))
D = lambda h: h.diff(rho)
P = lambda l: s.legendre(l,m)
U, T, B = f*P(2), -m*(3*f+D(f))/2, g
# Spherical components of u are R*(U, sin(theta)*T, sin(theta)*B).
ar = U*(U+D(U))-(1-m*m)*(T*U.diff(m)+T*T+B*B)
at = U*(2*T+D(T))+T*(m*T-(1-m*m)*T.diff(m))-m*B*B
ap = U*(2*B+D(B))+T*(2*m*B-(1-m*m)*B.diff(m))
q = s.Poly((3*ar+D(ar)+2*m*at-(1-m*m)*at.diff(m)).expand(),m)
print("Legendre modes of -laplacian(p) = div((u.grad)u):")
for l in range(q.degree()+1):
    ql = s.factor(s.integrate(q.as_expr()*P(l),(m,-1,1))*(2*l+1)/2)
    if ql != 0:
        print(l,ql)
print("azimuthal acceleration / (R sin(theta)):",s.collect(s.expand(ap),m))
print("swirl shell diagonal pressure weights, n=0,2,4:")
print([s.integrate(-(1-m*m)*P(n+1).diff(m)**2/2,(m,-1,1)) for n in (0,2,4)])
```
