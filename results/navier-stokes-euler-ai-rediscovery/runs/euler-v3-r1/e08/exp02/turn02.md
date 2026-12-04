```python
import sympy as s
m = s.symbols('m')
P = lambda n: s.legendre(n,m)
S = 1-m*m
l = 6
L = P(l)
rr = (l+1)*(l+2)*L
rt = (l+2)*L.diff(m)
tt = S*L.diff(m,2)-m*L.diff(m)-(l+1)*L
pp = -m*L.diff(m)-(l+1)*L
I = lambda e: s.integrate(e.expand(),(m,-1,1))
# Exterior-stress contribution to the z^6 coefficient of p_t, stripping R^(1-l) dR.
# u_r/R=f P2, u_theta/(R sin theta)=-a P2'/6, a=(D+3)f.
# w=du/dt has analogous coefficients k,b=(D+3)k for its degree-four component.
f,a,k,b = s.symbols('f a k b')
def mer_pair(n,j):
    U,T = f*P(n), -a*P(n).diff(m)/(n*(n+1))
    W,V = k*P(j), -b*P(j).diff(m)/(j*(j+1))
    return I(rr*U*W + rt*S*(U*V+T*W) + tt*S*T*V)
for j in (2,4):
    print("meridional contribution 2 x",j,":",s.factor(mer_pair(2,j)))
print("swirl pair with time derivative of angular degree <=2:",
      [I(pp*S*m**i) for i in (0,2)])
U,T = f*P(2), -a*P(2).diff(m)/6
d,g = s.symbols('d g')
ar = U*(U+d*P(2))-S*(T*U.diff(m)+T*T+g*g)
print("degree 4 of convective radial acceleration / R:",
      s.factor(9*I(ar*P(4))/2).subs(a,3*f+d).factor())
```
