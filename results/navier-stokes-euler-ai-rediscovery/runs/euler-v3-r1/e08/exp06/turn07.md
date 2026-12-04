```python
import sympy as S

# Calibrate a fixed smooth compact background to the accelerating affine-core
# jet, then perturb it by data tending to zero even in H^(9/2) and C^3.
r, z, s, q, v = S.symbols("r z s q v", positive=True)
m = S.symbols("m", real=True)
psi = r**2*z*S.Function("chi")(r**2+z**2)/2  # chi=1 on s<=1, zero on s>=2
ur, uz = -S.diff(psi,z)/r, S.diff(psi,r)/r
assert S.simplify(S.diff(r*ur,r)/r + S.diff(uz,z)) == 0
# Add azimuthal velocity r*chi. The core velocity is A x.
A = S.Matrix([[-S.Rational(1,2),-1,0],[1,-S.Rational(1,2),0],[0,0,1]])
lap_p = -S.trace(A*A)

# In a separate shell 3<s<4 take azimuthal speed
# f(s)*sqrt(1-m²)*sqrt(T+u*C2(m)+w*C4(m)).
# T>6|u|+15|w| ensures a smooth positive last factor.
C = [S.gegenbauer(n,S.Rational(3,2),m) for n in (0,2,4)]
def axis_integral(c):
    weight = (1-m**2)*c
    jac = weight.subs(m,(1+q**2-v**2)/(2*q))/(q*v**2)
    F = S.integrate(S.expand(jac),v)
    return S.factor(F.subs(v,1+q)-F.subs(v,1-q))
k0,k2,k4 = map(axis_integral,C)
assert (k0,k2,k4) == (S.Rational(4,3),24*q**2/7,60*q**4/11)
assert [S.integrate((1-m**2)*c,(m,-1,1)) for c in C] == [S.Rational(4,3),0,0]
H2 = z**2-r**2/2
H4 = z**4-3*z**2*r**2+3*r**4/8
for H in [H2,H4]:
    assert S.expand(S.diff(H,r,2)+S.diff(H,r)/r+S.diff(H,z,2)) == 0

# Harmonic continuation of the nonconstant axial shell pressure into s<3.
# I3 and I5 denote ∫f(s)^2 s^(-3)ds and ∫f(s)^2 s^(-5)ds.
I3,I5 = S.symbols("I3 I5", positive=True)
u,w,h2,h4 = S.symbols("u w h2 h4", real=True)
pc = -(u*I3*(k2/q**2)*H2+w*I5*(k4/q**4)*H4)/2
jet = lambda f: S.expand(f).subs({r:0,z:0})
pzz = h2+jet(S.diff(pc,z,2))
prrrr = h4+jet(S.diff(pc,r,4))
cal = S.solve([pzz+2, prrrr],[u,w], dict=True)[0]
assert pzz.subs(cal).expand() == -2 and prrrr.subs(cal).expand() == 0
prr = (lap_p+2)/2
assert prr == S.Rational(5,4)
print("shell calibration for arbitrary background jets:", cal)
print("calibrated p_rr, p_zz, p_rrrr:", prr,-2,0)
print("initial J', J'', L', L'':",1,2,-S.Rational(1,2),1-prr)

# In each dyadic inner annulus multiply only the swirl by
# sqrt(1+eta*λ²*g(s/λ)*C4(m)). The mixed meridional-swirl kernel on
# the axis vanishes: the displacement and poloidal velocity have no θ component.
R,Z,U,V,b,b0 = S.symbols("R Z U V b b0", real=True)
h = S.Matrix([R,0,Z])
def numerator(t):
    vel = S.Matrix([U,t,V])
    return 3*vel.dot(h)**2-vel.dot(vel)*h.dot(h)
assert S.simplify(numerator(b)-numerator(b0)+(b**2-b0**2)*h.dot(h)) == 0

lam,a,N,M = S.symbols("lam a N M", positive=True)
eta = S.symbols("eta", real=True)
ax_density = -eta*lam**2*s**2/(2*s)*k4.subs(q,z/s)
assert S.factor(lam*ax_density.subs(s,lam*a)) == -30*eta*z**4/(11*a**3)
# M=∫_1^2 a^-3*g(a)da>0. Energy is unchanged on each sphere by orthogonality.
delta_p = -30*eta*N*M*H4/11
Bacc = -jet(S.diff(delta_p,r,4))/6
assert Bacc == 45*eta*N*M/11

# δvelocity per shell is eta*λ³ times a uniformly smooth annular profile
# (rationalize sqrt(1+x)-1). At derivative order 4, the profile scales
# as eta/λ. Its squared Ḣ^(1/2) seminorm has scale exponent zero:
# two 3D volume factors and Gagliardo kernel |x-y|^-4.
assert 2*(3-4)+2*3-4 == 0
# At (x,y) at most two summands of the derivative difference are nonzero.
x,y = S.symbols("x y", real=True)
assert S.expand(2*(x**2+y**2)-(x-y)**2-(x+y)**2) == 0
# Hence H^(9/2) cost <= C sqrt(N)|eta|, not C N|eta|.
eps = S.symbols("eps", positive=True)
size = eps*N**(-S.Rational(3,4))
assert S.limit(S.sqrt(N)*size,N,S.oo) == 0
assert S.limit(Bacc.subs(eta,size),N,S.oo) == S.oo
print("H^(9/2) perturbation bound up to a fixed factor:", S.sqrt(N)*size)
print("C^3 perturbation bound up to a fixed factor:", size)
print("opposite launch curvatures at identical energy and core Hessian:",
      Bacc.subs(eta,-size), Bacc.subs(eta,size))
```
