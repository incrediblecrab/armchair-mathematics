```python
import sympy as s
u, r, m = s.symbols("u r m", real=True)
c = 10*u**3 - 15*u**4 + 6*u**5
cp, cpp = s.diff(c,u), s.diff(c,u,2)
assert s.factor(cp) == 30*u**2*(u-1)**2
CB2 = s.integrate(cp**2/(1+u)**4,(u,0,1))/(2*s.pi)
print("quintic cutoff C_B^2:", s.expand(CB2), "C_B:", s.N(s.sqrt(CB2)))

# F=4*pi*(phi-grad h)=N*Y*n+T*m*(e_z-m*n).
f = s.Function("f")(r)  # chi-1
N = -3*f/r**4
T = (6*f-3*r*s.diff(f,r))/r**4
Y = 3*m**2-1
rr = s.diff(N,r)*Y
rt_coef = (s.diff(T,r)+(6*N-T)/r)/2  # multiply by m*sqrt(1-m^2)
tt = (N*Y+T*(1-2*m**2))/r
pp = (N*Y-T*m**2)/r
assert s.simplify(rr+tt+pp)==0
for term in [rr,rt_coef,tt,pp]:
    print("scaled shell strain entry:", s.collect(s.expand(r**5*term),
          [s.diff(f,r,2),s.diff(f,r),f]))
# Supremum bound for d^5||D_sym F|| by the symmetric row-sum bound.
CD = (36+s.Rational(21,2)*s.Rational(15,8)+s.Rational(3,4)*6)/(4*s.pi)
print("C_D upper bound:", CD)

# On epsilon=2e -> e, using u=(t-a)/e, J=k/epsilon.
# Units k^2/e^4; affine annulus B=-1/epsilon.
eps = 2-u
w, B = eps**-3,-eps**-1
edge = (w*B).subs(u,1)-(w*B).subs(u,0)
var = -s.integrate(s.diff(w,u)*B,(u,0,1))
I = s.integrate(w/eps**2,(u,0,1))
print("endpoint, weight-derivative, stress multiplier:", edge,var,-I)
assert s.simplify(edge+var+I)==0

# Endpoint-free test for a sustained required negative exterior curvature.
eta = u*(1-u)
M = s.integrate(eta/eps**2,(u,0,1))
G = s.integrate(s.diff(eta,u)**2,(u,0,1))
print("time bump: curvature mass, squared derivative cost, sup:", M,G,eta.subs(u,s.Rational(1,2)))
# C_D*y^2/4 + C_B*y/sqrt(3) >= (79/70+2*g^2/5)*M,
# y^2=e/d^5 * integral over the full leg of annular kinetic energy.
kappa = s.Rational(79,70)
bcoef = s.sqrt(CB2*G)
root = 2*kappa*M/(bcoef+s.sqrt(bcoef**2+CD*kappa*M))
print("uniform necessary lower bound for y^2 (g=0 is weakest):",s.N(root**2))
```
