```python
import sympy as s

# Unit observation circle. Center a meridional packet at rho=1-d*D.
# In packet coordinates (xi,eta), use streamfunction d*eta*f(xi^2+eta^2).
# The physical velocity components are (A,B)/rho, so divergence is exactly zero.
xi, eta, f0, f1 = s.symbols("xi eta f0 f1", real=True)
w = xi + s.I*eta
A, B = f0 + 2*eta**2*f1, -2*xi*eta*f1
assert s.expand(A + s.I*B - (f0 + (xi**2 + eta**2 - w**2)*f1)) == 0

# Check the complex form of the tangent-integrated kernel from turn 8.
X, Z, a, b = s.symbols("X Z a b", real=True)
S, L = X**2 + Z**2, a*X + b*Z
num = (2*a*L + X*(a*a+b*b))*S - 4*X*L**2
assert s.expand(num + s.re((a+s.I*b)**2*(X-s.I*Z)**3)) == 0

# Thus the planar pressure coefficient is -1/pi times the real part of
# integral (A+iB)^2/(D-w)^3 dxi deta. With w=ell*q, |q|=1,
# the pole D/ell is outside every packet circle: the mean is the residue at 0.
q = s.symbols("q")
D = s.symbols("D", real=True, nonzero=True)
ell = s.symbols("ell", positive=True)
J = (f0 + ell**2*(1-q**2)*f1)**2 / (D-ell*q)**3
mean = s.factor(s.residue(J/q, q, 0))
assert s.simplify(mean - (f0+ell**2*f1)**2/D**3) == 0

# Use a genuinely smooth compact packet: f(h and beyond)=0,
# f(sigma)=exp(-sigma/(h-sigma)) below h, with sigma=ell^2.
# Angular integration leaves -D^(-3) integral (f+sigma*f')^2 d sigma.
sigma, h, t = s.symbols("sigma h t", positive=True)
f = s.exp(-sigma/(h-sigma))
fp = s.diff(f, sigma)
assert s.simplify((f+sigma*fp)**2 - sigma**2*fp**2 - s.diff(sigma*f**2,sigma)) == 0
sub = h*t/(1+t)
density = s.simplify((sigma**2*fp**2).subs(sigma,sub)*s.diff(sub,t))
assert s.simplify(density - h*t**2*s.exp(-2*t)) == 0
coeff = -s.integrate(density, (t,0,s.oo))/D**3
assert s.simplify(coeff + h/(4*D**3)) == 0
for side, gap in [("inner",1), ("outer",-1)]:
    print(side, "packet, limit of d * radial pressure derivative:",
          coeff.subs({h:s.Rational(1,4), D:gap}))
```
