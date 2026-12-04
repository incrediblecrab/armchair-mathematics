```python
import sympy as S

# Axisymmetric swirl shell with |u|² = A² f(s/D)² (1-m²)(1+e*C4(m)),
# s=|y|, m=y_z/s. Its stress contracted with Hess(1/|ze_z-y|)
# on the axis is exactly -|u|²/|ze_z-y|³, since u·(ze_z-y)=0.
m, e, q, v = S.symbols("m e q v", real=True)
C4 = S.gegenbauer(4, S.Rational(3, 2), m)
weight = (1-m**2)*(1+e*C4)
mass = S.integrate(weight, (m, -1, 1))
assert mass == S.Rational(4, 3)
print("C4 =", C4, "; angular mass =", mass)

# Exact interior axis potential, not a truncated Taylor series:
# for 0<q=z/s<1 put v=sqrt(1-2*q*m+q²). Parity covers -1<q<0.
integrand = (weight.subs(m, (1+q**2-v**2)/(2*q))/(q*v**2)).expand()
primitive = S.integrate(integrand, v)
axis = S.factor(primitive.subs(v, 1+q)-primitive.subs(v, 1-q))
assert S.expand(axis - mass - S.Rational(60, 11)*e*q**4) == 0
print("axis angular integral =", axis)

# The unique regular degree-four axisymmetric solid harmonic with axial
# value z^4 has equatorial value (3/8)r^4.
r, z = S.symbols("r z", real=True)
H4 = z**4 - 3*z**2*r**2 + S.Rational(3, 8)*r**4
assert S.expand(S.diff(H4,r,2)+S.diff(H4,r)/r+S.diff(H4,z,2)) == 0
# Radial moments I_k=∫_1^2 a^k f(a)^2 da. Eliminate A² using shell energy E.
# pi from azimuth, 1/(4*pi) from Newton, and the axis kernel carries a minus.
A2, D, I2, Im5, E = S.symbols("A2 D I2 Im5 E", positive=True)
energy = 2*S.pi*mass*A2*D**3*I2
p4solid = -A2/2 * S.expand(axis).coeff(q,4) * Im5/D**4 * H4
defect = S.factor((S.diff(p4solid,r).subs(z,0)/r -
                   S.diff(p4solid,r,2).subs({z:0,r:0})).subs(A2,E*A2/energy))
print("p_ext,r/r - p_ext,rr(0) =", defect)
assert S.simplify(defect + 135*e*E*Im5*r**2/(88*S.pi*I2*D**7)) == 0

# General separated-stress upper bound: a,b,k are dot products of unit
# vectors (stress direction, differentiation direction, displacement).
# Compute the fourth directional derivative at unit displacement, then use
# homogeneity -7. The coefficient l1 bound needs no angle compatibility.
a,b,k,h = S.symbols("a b k h", real=True)
R2 = 1+2*b*h+h**2
K = 3*(k+a*h)**2*R2**(-S.Rational(5,2)) - R2**(-S.Rational(3,2))
d4 = S.Poly(S.diff(K,h,4).subs(h,0), a,b,k)
C = sum(abs(x) for x in d4.coeffs())
print("fourth directional derivative polynomial:", d4.as_expr())
print("uniform |D_e^4 K_u(x)| bound:", C, "* |u|²/(4*pi*|x|^7)")
print("exterior even pressure defect constant for r<=D/2:", C*2**7/(24*S.pi))
```
