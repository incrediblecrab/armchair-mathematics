```python
import sympy as s

R, r, a, b = s.symbols('R r a b', positive=True)
f = s.Function('f')(R)
d, dd = f.diff(R), f.diff(R, 2)
Q = s.Rational

# S_l are the Legendre coefficients of -Delta p from turn 1.
S2 = a**2*(Q(8,21)*R**2*d**2 + Q(24,7)*R*f*d
           + (-Q(4,21)*R**3*d + Q(4,7)*R**2*f)*dd) + Q(4,3)*b**2*R*f*d
S4 = a**2*(Q(192,35)*R**2*d**2 + Q(48,35)*R*f*d
           + (Q(16,35)*R**3*d - Q(48,35)*R**2*f)*dd)
F2 = a**2*(-Q(2,21)*R**2*d**2 + Q(4,7)*R*f*d + Q(10,7)*f**2) + Q(2,3)*b**2*f**2
F4 = a**2*(Q(8,35)*d**2 - Q(48,35)*f*d/R)
assert s.expand(S2/R - F2.diff(R)) == 0
assert s.expand(S4/R**3 - F4.diff(R) - Q(48,7)*a**2*d**2/R) == 0

# f=1 on a ball containing r, f=0 outside a larger ball.
# For l>0 the regular decaying Poisson solution on the plateau is
# p_l(r) = r^l/(2l+1) * int_r^infty S_l(R) R^(1-l) dR.
D = s.symbols('D', positive=True)  # int_0^infty f'(R)^2/R dR
I2 = -F2.subs({d: 0, f: 1})
I4 = Q(48,7)*a**2*D
S0 = 6*a**2 - 2*b**2
p_core_plane = -S0*r**2/6 + r**2*s.legendre(2,0)*I2/5 + r**4*s.legendre(4,0)*I4/9
pr_over_r = s.expand(p_core_plane.diff(r)/r)
# Along this circle g=b*r^2 at t=0, r''=g^2/r^3-p_r, h=-r'/r.
print("p_r/r at t=0:", pr_over_r)
print("r''/r at t=0:", s.expand(b**2-pr_over_r))
print("h'(0):", s.expand(a**2-b**2+pr_over_r))
```
