```python
import sympy as s

# Compare the evolving annulus with the least-energy solenoidal field
# matching the affine core's normal velocity. Normalize d=1 and strain=1.
r, m, u, gamma = s.symbols("r m u gamma", real=True)
P = (3*m**2-1)/2
avg = lambda f: s.integrate(s.expand(f), (m, -1, 1))/2
F = (r**2-32/r**3)/98
Fr = s.diff(F, r)
assert s.simplify(s.diff(r**2*Fr, r)-6*F) == 0
assert Fr.subs(r,1) == 1 and F.subs(r,2) == 0
# V*=grad(F P). For div w=0 and w.n=0 at r=1, integration by parts
# gives <V*,w>=0 since F(2)=0; the energy difference is exactly ||w||².
G2 = (1-m**2)*s.diff(P,m)**2
K = 4*s.pi*s.integrate(r**2*Fr**2*avg(P**2)+F**2*avg(G2), (r,1,2))
assert s.simplify(K+4*s.pi*F.subs(r,1)/5) == 0

# B(V*) = bstar * integral chi'(r) dr, independent of cutoff shape.
bstar = s.simplify(-(2*Fr*avg(P**2)+F/r*avg(G2))/r)
assert bstar == -s.Rational(1,49)
# S(V*) = integral V* tensor V* : D(phi-grad h) on the annulus.
# div(V* tensor V*)=grad(|V*|²/2); the test vanishes at the outer
# sphere and equals -grad h at the inner sphere, leaving only this trace.
L = F.subs(r,1)
sstar = avg(-3*P**3 + (2*L+3*L**2)*P*G2)

# Independently integrate the shell strain for the quintic cutoff.
f0, f1, f2 = s.symbols("f0 f1 f2")  # chi-1, r chi', r² chi''
rr = (36*m**2-12)*f0 + (3-9*m**2)*f1
rt = -3*f2/2 + 9*f1 - 24*f0  # multiply by m sqrt(1-m²)
tt = (9-21*m**2)*f0 + (6*m**2-3)*f1
bulk = (Fr**2*avg(P**2*rr) + 2*Fr*F/r*avg(3*P*m**2*(1-m**2)*rt)
        + (F/r)**2*avg(G2*tt))/r**3
chi = 10*(r-1)**3 - 15*(r-1)**4 + 6*(r-1)**5
bulk = bulk.subs({f0:chi-1, f1:r*s.diff(chi,r), f2:r**2*s.diff(chi,r,2)})
assert s.simplify(s.integrate(s.expand(bulk),(r,1,2))-sstar) == 0
print("minimum shell energy K, B coefficient, stress coefficient:", K, bstar, sstar)

# On the completed affine doubling epsilon=2e -> e, V* scales as 1/epsilon.
# Hfar(V*)=(bstar-sstar)/epsilon² in the localized identity, but the
# required Hfar is -kappa/epsilon². Test this mismatch with eta=u(1-u).
kappa = s.Rational(79,70)+2*gamma**2/5
deficit = s.expand(kappa + bstar - sstar)
print("required signed mismatch coefficient:", deficit)
eta = u*(1-u)
M = s.integrate(eta/(2-u)**2,(u,0,1))
I = s.integrate(eta**2/(2-u)**2,(u,0,1))
G = s.integrate(s.diff(eta,u)**2,(u,0,1))
CB = s.sqrt((112290-162000*s.log(2))/s.pi)
CD = 963/(64*s.pi)
# y²=(e/d⁵) integral ||v-V*||² dt. The linear stress cross term
# costs at most 2 CD sqrt(K I) y; B costs CB sqrt(G) y. No endpoint cost.
linear = CB*s.sqrt(G)+2*CD*s.sqrt(K*I)
quad = CD/4
D = deficit.subs(gamma,0)*M  # weakest among all real gamma
assert D.evalf() > 0
gap = (2*D/(linear+s.sqrt(linear**2+4*quad*D)))**2
print("uniform lower bound for normalized excess shell energy:", gap.evalf(10))
print("normalized total shell energy: kinematic floor, improved floor:",
      (K/2).evalf(10), (K/2+gap).evalf(10))
```
