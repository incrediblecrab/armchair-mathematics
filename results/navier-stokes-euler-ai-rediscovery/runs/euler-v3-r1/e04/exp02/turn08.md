```python
import sympy as s

# Test whether the meridional pressure can overwhelm the favorable swirl sign.
# Observation (1,0,0); source on a shrinking toroidal packet. In rescaled
# coordinates its separation tends to (X,-u,Z), where u is tangential.
X, Y, Z, u, A, B = s.symbols("X Y Z u A B", real=True)
S = X**2 + Z**2
G = (S + Y**2)**(-s.Rational(1,2))
def directional(f):
    return A*s.diff(f,X) + B*s.diff(f,Z)

# 4*pi times the normal-velocity contraction of the 3D pressure kernel.
L = A*X + B*Z
C = 2*A*L + X*(A*A+B*B)
kernel = 3*C/(S+u*u)**s.Rational(5,2) - 15*X*L**2/(S+u*u)**s.Rational(7,2)
assert s.simplify(s.diff(directional(directional(G)),X).subs(Y,-u) - kernel) == 0

# Integrate along the tangent line via v=u/sqrt(S+u²).
v = s.symbols("v", real=True)
q = s.symbols("q", positive=True)
for k in (2,3):
    density = (1-v*v)**(k-1)/q**k
    subst = u/s.sqrt(q+u*u)
    assert s.simplify(density.subs(v,subst)*s.diff(subst,u)
                      - (q+u*u)**(-k-s.Rational(1,2))) == 0
    print("line integral for k =", k, ":", s.integrate(density,(v,-1,1)))

# Restore the Newton normalization. The limiting packet pressure is
# d^{-1} times the integral of this kernel against normal-plane area.
K = (C/S**2 - 4*X*L**2/S**3)/s.pi
G2 = -s.log(S)/(4*s.pi)
assert s.simplify(K-s.diff(directional(directional(G2)),X)) == 0
print("pi times limiting pressure kernel at a radial separation:",
      s.factor(s.pi*K.subs(Z,0)))
print("oddness under reversal of the separation:",
      s.simplify(K + K.subs({X:-X,Z:-Z},simultaneous=True)))
```
