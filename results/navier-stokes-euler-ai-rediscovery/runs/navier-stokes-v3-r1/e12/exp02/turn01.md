```python
import sympy as sp

x, y, z, s, q = sp.symbols("x y z s q", real=True)
pi, sin, cos, r = sp.pi, sp.sin, sp.cos, sp.sqrt(2)
V = sp.Matrix([cos(x+y)-sin(y), 0, -sin(x)])

def curl(v):
    return sp.Matrix([v[2].diff(y)-v[1].diff(z),
                      v[0].diff(z)-v[2].diff(x),
                      v[1].diff(x)-v[0].diff(y)])

U = curl(V)
L = sp.Matrix([0, cos(x), cos(y)+r*sin(x+y)])  # |D|U by Fourier radii
a, b = (L+curl(U))/2, (L-curl(U))/2
T = 2*U.dot(a.cross(b))
factor = (r-1)*cos(x)*sin(x+y)*(sin(y)-cos(x+y))
assert sp.simplify(sp.expand(T-factor)) == 0

# q = pi/4 + x/2 (mod pi), s = x+y (mod 2*pi).
# Reflection (q,s) -> (pi-q,-s) preserves T, so use 0 < q < pi/2.
phase = 4*(r-1)*sin(q)**2*cos(q)*sin(s)*sin(s-q)
assert sp.trigsimp(sp.expand_trig(
    factor.subs({x: 2*q-pi/2, y: s-2*q+pi/2}, simultaneous=True)-phase
)) == 0
assert sp.trigsimp(phase.subs({q: pi-q, s: -s}, simultaneous=True)-phase) == 0

# On the reduced range, positive s intervals are (q,pi) and (pi+q,2*pi).
def cell_avg(expr):
    return sp.simplify(2/pi*sp.integrate(expr, (q, 0, pi/2)))

positive_fraction = cell_avg((pi-q)/pi)
positive_mean = cell_avg(sp.integrate(phase, (s, q, pi))/pi)
signed_mean = cell_avg(sp.integrate(phase, (s, 0, pi))/pi)
pt = {x: 0, y: pi/2}
g_pt = sp.simplify(T.subs(pt)/(2*sp.sqrt(U.dot(U).subs(pt))*
                                sp.sqrt((a.dot(a)+b.dot(b)).subs(pt))))
assert positive_fraction == sp.Rational(3, 4)
assert sp.simplify(positive_mean/(r-1)-sp.Rational(3, 16)-1/pi**2) == 0
assert sp.simplify(signed_mean-(r-1)/4) == 0
assert sp.simplify(g_pt-(r-1)/4) == 0
print("fraction with g>0:", positive_fraction)
print("mean positive transfer / (sqrt(2)-1):", sp.simplify(positive_mean/(r-1)))
print("mean signed transfer:", signed_mean)
print("g at (0,pi/2,0):", g_pt)
```
