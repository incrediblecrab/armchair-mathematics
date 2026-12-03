```python
import sympy as s

# Split the axisymmetric pressure into meridional and swirl contributions.
# Adding W e_theta to a meridional velocity changes (U.grad)U by
# -W^2/rho e_rho plus an axisymmetric azimuthal field (divergence zero).
# Write F=(W^2/rho)e_rho. Then grad p_sw is the gradient projection of F,
# and F-grad p_sw is reconstructed from curl F by Biot-Savart.
r, rho = s.symbols("r rho", positive=True)
z, th = s.symbols("z th", real=True)
c, sn = s.cos(th), s.sin(th)
W = s.Function("W")(rho, z)
Q = r*r + rho*rho - 2*r*rho*c + z*z
D = s.Matrix([r-rho*c, -rho*sn, -z])
et = s.Matrix([-sn, c, 0])
assert s.trigsimp(D.dot(D)-Q) == 0
assert s.simplify(et.cross(D)[0] + z*c) == 0
assert s.simplify(rho*s.diff(W**2/rho,z)-s.diff(W**2,z)) == 0

# At (r,0,0), omit the common factor 1/(4*pi).
# p_sw,r integrates Kr * d_rho(W^2); the complementary acceleration
# F_r-p_sw,r integrates Kz * d_z(W^2), both against dtheta drho dz.
Kr = (r-rho*c)/Q**s.Rational(3,2)
Kz = -z*c/Q**s.Rational(3,2)
assert s.trigsimp(s.diff(Kr,rho) + s.diff(Kz,z)
                  - s.diff(sn/Q**s.Rational(3,2),th)) == 0

# The signed acceleration kernel after angular integration is positive
# against -z*d_z(W^2), since the total theta derivative integrates to zero.
positive = 3*r*rho*sn**2/Q**s.Rational(5,2)
assert s.trigsimp(c/Q**s.Rational(3,2) - positive
                  - s.diff(sn/Q**s.Rational(3,2),th)) == 0
print("Exact midplane centrifugal remainder:")
print("4*pi*(W(r,0)^2/r - p_sw,r) = integral (-z*d_z(W^2))*3*r*rho*sin(theta)^2/Q^(5/2).")
print("Thus z*d_z(W^2)<=0 gives H_sw <= g^2 at every r>0, not just for thin tubes.")
```
