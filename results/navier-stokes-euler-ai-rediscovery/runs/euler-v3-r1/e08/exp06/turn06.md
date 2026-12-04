```python
import sympy as S

# Stack smooth toroidal stress perturbations on disjoint annuli λ<s<2λ,
# λ=2^(-j), j=1,...,N. The base velocity is (-y₂,y₁,0) inside s<=1,
# cut off radially outside. On each annulus multiply velocity by
# sqrt(1+e*λ²*f(s/λ)*C4(m)), m=y₃/s, 0<=f<=1 smooth supported in (1,2).
m, v = S.symbols("m v", real=True)
q, s, a, lam, z, r = S.symbols("q s a lam z r", positive=True)
e = S.symbols("e", real=True)
C4 = S.gegenbauer(4, S.Rational(3, 2), m)
assert S.integrate((1-m**2)*C4, (m,-1,1)) == 0  # energy on each sphere unchanged
crit = [-1, 0, 1, 1/S.sqrt(3), -1/S.sqrt(3)]
assert S.factor(S.diff(C4,m)) == S.Rational(105,2)*m*(3*m**2-1)
assert max(abs(C4.subs(m,x)) for x in crit) == 15

def axis_kernel(weight):
    # v=sqrt(1+q²-2qm), 0<q<1. Newtonian tensor contracted with
    # azimuthal stress gives the negative of this angular kernel.
    g = (weight.subs(m,(1+q**2-v**2)/(2*q))/(q*v**2)).expand()
    F = S.integrate(g,v)
    return S.factor(F.subs(v,1+q)-F.subs(v,1-q))

k0 = axis_kernel(1-m**2)
k4 = axis_kernel((1-m**2)*C4)
assert k0 == S.Rational(4,3) and k4 == 60*q**4/11

# For s<z the base angular integral is k0*(s/z)^3 by inversion.
# All s>1 add a constant when z<1. Inside the base plateau Δp=2.
base_axis = -k0/2*(S.integrate(s**4,(s,0,z))/z**3 + S.integrate(s,(s,z,1)))
base = (2*r**2+z**2)/5
def lap(p):
    return S.expand(S.diff(p,r,2)+S.diff(p,r)/r+S.diff(p,z,2))
assert lap(base) == 2 and S.diff(base_axis-base.subs(r,0),z).simplify() == 0

# Contribution before multiplying by f(a)da, at s=λa, ds=λda.
# The factors ƛ², s², s², s^-3 come respectively from the perturbation,
# baseline stress, spherical Jacobian, and pressure kernel.
density = -e*lam**2*s**2*s**2/(2*s**3)*k4.subs(q,z/s)
shell = S.factor(lam*density.subs(s,lam*a))
assert shell == -30*e*z**4/(11*a**3)
print("one interior axial shell contribution per f(a)da:", shell)

# M = ∫_1^2 a^-3 f(a) da. Every scale contributes the same harmonic quartic.
N, M = S.symbols("N M", positive=True)
H4 = z**4-3*z**2*r**2+S.Rational(3,8)*r**4
assert lap(H4) == 0
p = base - 30*e*N*M*H4/11   # up to a constant, for |x|<2^(-N)
peq = p.subs(z,0)
defect = S.factor(S.diff(peq,r)/r-S.diff(peq,r,2).subs(r,0))
p4 = S.diff(peq,r,4)
assert defect == -45*e*N*M*r**2/11 and p4 == -270*e*N*M/11
print("core Hessian (radial, axial):", S.diff(peq,r,2).subs(r,0), S.diff(p,z,2).subs({r:0,z:0}))
print("core pressure defect:", defect, "; p_rrrr:", p4)
print("affine-launch normalized relative acceleration w_σσ(0,d)/d²:", -defect/r**2)

# With y=λY, subtracting baseline velocity and rationalizing gives λ³
# times a uniformly smooth fixed-annulus profile, including at λ=0.
V, b = S.symbols("V b", real=True)
old = lam*V*(S.sqrt(1+e*lam**2*b)-1)
new = lam**3*V*e*b/(1+S.sqrt(1+e*lam**2*b))
assert S.simplify((old-new)*(1+S.sqrt(1+e*lam**2*b))) == 0
print("order-k velocity derivative per shell: O(λ^(3-k)); supports disjoint")
print("squared L² cost of fourth velocity derivatives per shell: O(λ), summable")
```
