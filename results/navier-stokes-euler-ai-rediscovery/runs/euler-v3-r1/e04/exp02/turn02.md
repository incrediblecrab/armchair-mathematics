```python
import sympy as s

# Average out the tangential derivatives before estimating a thin swirl torus.
# The Newton kernel here omits 1/(4*pi).
r, rho = s.symbols("r rho", positive=True)
z, c = s.symbols("z c", real=True)
Q = r*r + rho*rho - 2*r*rho*c + z*z
G = Q**(-s.Rational(1, 2))
angular_second = (1-c*c)*s.diff(G,c,2) - c*s.diff(G,c)
swirl_hessian = (3*r*r*(1-c*c)-Q)/Q**s.Rational(5,2)
assert s.simplify(rho**2*swirl_hessian - angular_second - rho*s.diff(G,rho)) == 0
# Thus the angle-integrated radial pressure kernel equals the integral of
# N/(rho*Q^(5/2)), since the periodic angular_second integrates to zero.
N = c*Q - 3*(r-rho*c)*(r*c-rho)
assert s.simplify(s.diff(G,r,rho) - N/Q**s.Rational(5,2)) == 0

# Observation r=1; source rho=1+d*a, z=d*b; set 2*sin(theta/2)=d*u.
d = s.symbols("d", positive=True)
a, b, u = s.symbols("a b u", real=True)
sub = {r:1, rho:1+d*a, z:d*b, c:1-d*d*u*u/2}
q0 = s.cancel(Q.subs(sub)/d**2).subs(d,0)
n0 = s.cancel(N.subs(sub)/d**2).subs(d,0)
assert s.expand(q0 - (a*a+b*b+u*u)) == 0
assert s.expand(n0 - (q0-3*a*a)) == 0

# Integrate the limiting angular kernel over the rescaled tangent line.
# With v=u/sqrt(a²+b²+u²), the endpoints are -1,1 for a²+b²>0.
v = s.symbols("v", real=True)
ell2 = a*a+b*b
density = 1/ell2 - 3*a*a*(1-v*v)/ell2**2
assert s.simplify(density.subs(v,u/s.sqrt(q0))*s.diff(u/s.sqrt(q0),u)
                  - n0/q0**s.Rational(5,2)) == 0
I = s.factor(s.integrate(density,(v,-1,1)))
print("limiting d² times angle-integrated kernel (omitting 1/(4*pi)):", I)
for name, ab in [("radial gap",(1,0)), ("vertical gap",(0,1))]:
    print(name, I.subs({a:ab[0], b:ab[1]}))
```
