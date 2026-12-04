```python
import sympy as sp

pi = sp.pi
k, r, s, t, m, L, R, eta, d, q, n = sp.symbols(
    "k r s t m L R eta d q n", positive=True
)

# Resolve turn 8's symbolic integration failure with a real antiderivative.
# Its limit at infinity is zero by exponential decay and bounded trigonometry.
a = s + t
primitive = -sp.exp(-a*k)*(a*sp.sin(k*r) + r*sp.cos(k*r))/(a*a + r*r)
assert sp.simplify(sp.diff(primitive, k) - sp.exp(-a*k)*sp.sin(k*r)) == 0
kernel = sp.factor(-primitive.subs(k, 0)/(2*pi**2*r))
assert sp.simplify(kernel - 1/(2*pi**2*(r*r + (s+t)**2))) == 0

# For lift-height mass mu({0<t<R}) <= m R^2, apply weighted Schur
# with weight 1/t. The boundary terms in integration by parts vanish.
w = 1/(t*(s+t)**2)
assert sp.limit(t**2*w, t, 0) == 0 and sp.limit(t**2*w, t, sp.oo) == 0
schur = sp.simplify(s*m/(2*pi**2)*sp.integrate(2*t*w, (t, 0, sp.oo)))
assert schur == m/pi**2

# Sharpness for this mass hypothesis alone: mu on one vertical line,
# dmu=2mt dt, test t^-1 restricted to [1,L], L>1.
rayleigh = m/pi**2 * sp.log((L+1)**2/(4*L))/sp.log(L)
assert sp.simplify(sp.limit(rayleigh, L, sp.oo) - schur) == 0
print("kernel:", kernel, "; sharp squared trace constant:", schur)

# F=d/s^2 on |x|<eta*s, 0<s<1. Mass computation for R<=1;
# larger R cannot increase mass/R^2. The unweighted vertex test diverges.
cone_m = sp.simplify(sp.integrate((4*pi/3)*(eta*t)**3*d/t**2, (t, 0, R))/R**2)
vertex_prim = 2*d/(pi*s**2)*(r-s*sp.atan(r/s))
assert sp.simplify(sp.diff(vertex_prim,r) - 4*pi*r**2*d/s**2/(2*pi**2*(r**2+s**2))) == 0
print("cone S/D upper bound:", 4*cone_m/pi**2,
      "; vertex potential per log height:", sp.simplify(s*vertex_prim.subs(r,eta*s)))

# At each physical time, cap the lifted positive overlap F at q>=0;
# impose the mass hypothesis ONLY on (F-q)_+ dx ds. Plancherel:
# int_0^infty |xi|^2 exp(-2s|xi|) ds = |xi|/2, hence int |H_s|^2 = A/2.
assert sp.integrate(k**2*sp.exp(-2*s*k), (s, 0, sp.oo)) == k/2
print("S <= (4m/pi^2) D + 2q A; q may vary with physical time")

# Static obstruction using the actual localized triad from turn 2.
# For u_n(x)=n u(nx), A_n=A, D_n=n^2 D and S_n=n^2 S.
# If m<=pi^2/4, then 2q A_n >= S_n-D_n. Even the weakest
# subviscous cap therefore incurs a nonvanishing cost per n^-2 slab
# whenever S/D>4/3. This compares snapshots, not solution trajectories.
A, D = sp.symbols("A D", positive=True)
cap_cost_lower = sp.simplify(((sp.Rational(4,3)-1)*n**2*D)/(2*A*n**2))
assert cap_cost_lower == D/(6*A)
print("necessary cap cost q/n^2 for scaled triad exceeds:", cap_cost_lower)
```
