```python
import sympy as s
m = s.symbols('m', real=True)
S = 1-m*m
P = lambda l: s.legendre(l,m)
avg = lambda q: sum(v/(k[0]+1) for k,v in s.Poly(q,m).terms() if k[0]%2 == 0)
# Thin l=2 meridional actuator at radius R, thickness eps:
# f = b eps^(2/3) F((r-R)/eps), h=(2f+rf')/6.
# Write Y = d_theta P2. In the radial integral of u_theta * (-A_theta)
# substitute integral F F' F'' = -integral (F')^3 /2.
# u_t,r is only O(1) after the full pressure cancels -A_r.
Ysq=S*P(2).diff(m)**2
DthetaY=S*P(2).diff(m,2)-m*P(2).diff(m)
density=s.factor(Ysq*(DthetaY-3*P(2)))
coeff={}
for l in range(0,13,2):
    k=-l-1
    Htt=k*P(l)+S*P(l).diff(m,2)-m*P(l).diff(m)
    coeff[l]=s.factor(-2*avg(Htt*density)/216)
print('theta density',density)
print('limiting p_t multipliers of b^3 R^(1-l) integral(F_prime^3):',coeff)
# Volume r^2 times Hess r^(-l-3) times the two tangential factors R^2.
radii=(2,3,4)
M=s.Matrix([[coeff[l]*s.Rational(R)**(1-l) for R in radii] for l in (2,4,6)])
print('response matrix',M,'det',s.factor(M.det()))
# Asymmetric bump seed, compact C^2 after extension by zero.
# Mollification preserves nonzero derivative cube integral.
y=s.symbols('y')
F=y**3*(1-y)**4
print('seed integral',s.integrate(s.diff(F,y)**3,(y,0,1)))
```
