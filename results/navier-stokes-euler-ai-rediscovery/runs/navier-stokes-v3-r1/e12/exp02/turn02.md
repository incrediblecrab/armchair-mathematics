```python
import sympy as sp

# Localize the periodic curl from turn 1 as curl(chi(X/R) V(X)),
# chi(Y) = exp(-|Y|^2/2). Compute the leading R^3 coefficients.
x, y, z = sp.symbols("x y z", real=True)
pi, r = sp.pi, sp.sqrt(2)
modes = [
    ((1, 0, 0), sp.Matrix([0, sp.cos(x), 0])),
    ((0, 1, 0), sp.Matrix([0, 0, sp.cos(y)])),
    ((1, 1, 0), sp.Matrix([0, 0, sp.sin(x+y)])),
]

def cell_quadratic(power):
    return sp.simplify(sum(
        sp.Integer(sum(j*j for j in k))**(sp.Rational(power, 2)) *
        sp.integrate(v.dot(v), (x, 0, 2*pi), (y, 0, 2*pi))/(2*pi)**2
        for k, v in modes
    ))

def gaussian_mass(power):
    return sp.integrate(sp.exp(-power*z**2/2), (z, -sp.oo, sp.oo))**3

M = 64
A = M**2 * cell_quadratic(1) * gaussian_mass(2)
D = M**2 * cell_quadratic(3) * gaussian_mass(2)
S = M**3 * (r-1)/4 * gaussian_mass(3)
ratio = sp.simplify(S/D)
assert sp.simplify(ratio - sp.Rational(4, 3)).is_positive
# For large R, S_R > (4/3)D_R, so W_epsilon >= D_R/(9 A_R).
print("cell A,D:", cell_quadratic(1), cell_quadratic(3))
print("localized S/D limit:", ratio)
print("lower bound on liminf W_epsilon:", sp.simplify(D/(9*A)))
```
