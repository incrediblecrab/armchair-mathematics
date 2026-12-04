```python
import sympy as s
r = s.symbols('r')
Rs = (3, 9, 27)
ls = (2, 4, 6)
rat = s.Rational
Ct = s.Matrix([
    rat(163510543032379189121221729847,171386999270697789875552256000),
    -rat(11267931727777876204037977033,12633670231954294225112137728),
    -rat(40451972925718311719007596611,57506202036206521332793344000)])
selft = s.diag(
    rat(38309805613740350696704908404977476,17194402941011477413461229),
    -rat(424436736824881920361298451473837568,3529696096693553285932357925),
    -rat(187463547481252007848147866980808192,262205995754378244097832303))
M = selft*s.Matrix([[rat(1,R)**(l+1) for R in Rs] for l in ls])
cubes = -M.inv()*Ct
assert Ct + M*cubes == s.zeros(3,1)
print("exact meridional amplitude cubes:",list(cubes))
print("nonzero Jacobian factors:", [s.sign(b) for b in cubes], s.sign(M.det()))

# Initial-pressure moments of the prototype. Its degree 2 moment is
# a pure boundary term; its degree 4 moment is strictly positive.
seed = s.Poly(r**13*(r-1)**6*(2-r)**6,r)
f = s.Poly.from_dict({(n,): v*(n+1)*(n-8)*(n-12) for (n,),v in seed.terms()},r)
h = (2*f+s.Poly(r,r)*f.diff())*rat(1,6)
def integ(poly,shift):
    ans = 0
    for (n,),v in poly.terms():
        k = n+shift+1
        assert k != 0
        ans += v*(s.Integer(2)**k - 1)/k
    return ans
p2 = rat(24,35)*integ(f*(f-2*h),-3)
p4 = rat(12,7)*integ((f-2*h)**2,-5)
assert p2 == 0 and p4 > 0
print("meridional prototype p moments:", p2,p4)

# Place a pure toroidal shell outside all other supports.
# u_phi = sin(theta) * psi(r/64) * (d+e*mu^2).
psi = s.Poly(r**4*(r-1)**4*(2-r)**4,r)
J2 = integ(psi**2,-3)/64**2
J4 = integ(psi**2,-5)/64**4
assert J2 > 0 and J4 > 0
C2 = rat(123,140)
C4 = rat(91838472808603,227141686886400) + sum(
    p4*abs(b)**rat(2,3)/R**4 for b,R in zip(cubes,Rs))
# Keep the radicals symbolic for an exact verification of both rows.
X,Y,U,V = s.symbols('C2 C4 J2 J4',positive=True)
e = s.sqrt(231*Y/(16*V))
d = (105*X/(16*U*e)-e)/3
assert s.simplify(X-rat(16,105)*U*e*(3*d+e)) == 0
assert s.simplify(Y-rat(16,231)*V*e**2) == 0
subs = {X:C2,Y:C4,U:J2,V:J4}
print("C4 before toroidal correction:",C4.evalf(10))
print("tor amplitudes d,e (orientation only):",d.subs(subs).evalf(10),e.subs(subs).evalf(10))
print("initial + first-time pressure residual rows 2,4 ; 2,4,6: all exactly zero")
```
