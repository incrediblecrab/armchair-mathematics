```python
from sympy import Rational as Q, Integer as Z

# Finite-width R^3 certificate. Use phi = normalized indicator(B_{1/2}) *
# even nonnegative smooth unit-mass mollifier supported in B_{1/8}.
# phi is constant 1/|B_{1/2}| on B_{3/8}, supported in B_1.
# Y(g) = eps^(3/2)||g||_2/||phi||_2, so Y(phi_eps^{*n}) <= 1.
# Y-inner products of matching quadratic profiles acquire theta2;
# matching one/cubic profiles have exactly the same factor by evenness.
theta2_lo = Q(1,64)       # 1/(|B_2| ||phi||_2^2)
theta1_lo = Q(3,8)**6   # integrate |a|,|b|<=3/16, |a+b|<=3/8
eps = Q(1,10**9)
eta = Q(1,10**6)

# vhat = sum P_xi h_k phi_eps(xi-k); J keeps balls B(k,2eps).
# P-projection error <= |xi-k| |h|/|k| <= eps. The bilinear
# divergence symbol M(xi)(a,c)=-i(a.xi)P_xi c is 2-Lipschitz:
# |d| ||P_xi-P_d|| <= |xi-d| (angle of the two lines).
# For each ordered pair or triple compare to freezing all symbols at
# their centers. Bounds below multiply the corresponding bump convolutions.
h = Q(3,2)               # > sqrt(2)
n0, n = 10*h*h, 12*h*h   # frozen/actual pair
dn = 2*2*h*h + 10*(h+h)
assert dn == 39
t0 = 15*h*n0
dt = 2*3*h*n + 15*(n+h*dn)
# dt applies in either interaction order; excluded pairs have zero
# contribution on BOTH sides since distinct integer centers are >=1 apart.
assert dt == Q(3051,2)
pairs, triples = 36, 2*6**3
b0,b,db = pairs*n0,pairs*n,pairs*dn
Lv,dLv = 6*6*h,6*(h+5)  # Lambda v and its error vs |k|h_k.
slope_err = 2*(Lv*db + dLv*b0)
ret_err = 2*(Lv*triples*dt + dLv*triples*t0)
# Total adds twice <b,Lambda b>. First replace b by frozen b,
# then replace |xi| by |d| on disjoint radius-2eps balls.
tot_err = ret_err + 2*(12*(b+b0)*db + 2*b0**2)
# Viscous slope loss <= 2 eta * 6^3 * 12 by disjointness and |h_k|^2=2.
slope_lo = 16*theta1_lo - eps*slope_err - 2*eta*6**3*12
ret_gap_lo = theta2_lo*Q(33996096,23725)-eps*ret_err
tot_gap_lo = theta2_lo*Q(1473288,1825)-eps*tot_err
print("coefficients of width error, slope / retained gap / total gap:",
      slope_err,ret_err,tot_err)
print("certified initial margins:",slope_lo,ret_gap_lo,tot_gap_lo)
assert slope_lo > Q(3,100) and ret_gap_lo > 22 and tot_gap_lo > 12

# Use the common derivative majorants rather than assuming jet persistence.
T = Q(1,10**14)
E2,E3 = Z(20437567488),Z(124111421669376)
assert T < Q(1,864)
assert slope_lo - E2*T > Q(3,100)
assert ret_gap_lo - 2*E3*T > 19
assert tot_gap_lo - 2*E3*T > 9
print("through normalized time", T,
      ": individual slopes > 3/100; truncated-minus-retained curvature > 19;",
      "full-minus-truncated curvature > 9")
```
