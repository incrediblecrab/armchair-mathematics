```python
from sympy import Rational as Q, Integer as Z

# Tune viscosity just below the zero of the common critical slope.
# theta1=<phi,phi*phi>/||phi||_2^2, theta2=||phi*phi||_2^2/||phi||_2^2.
# Young and Cauchy-Schwarz: 0<theta1<=1, theta1^2<=theta2<=1.
# In frozen-center jets each cubic term acquires theta1, each quartic
# term theta2. Quadratic viscosity terms acquire neither factor.
T = Q(1,10**14)
theta1_min,theta2_min = Q(3,8)**6,Q(1,64)
assert 16*theta1_min > 600*T
# eta=(16*theta1-600*theta2*T)/1728, so 0<eta<=theta1/108.
# Frozen slope = 600*theta2*T. Truncated frozen curvature is
# 70272*eta^2-(10304/5)*eta*theta1-(8064/25)*theta2.
assert Q(70272,108) < Q(10304,5)
w_hi = -Q(8064,25)
w_lo = w_hi-Q(10304,5*108)
j_hi = w_hi-Q(33996096,23725)
u_lo = w_lo+Q(1473288,1825)
print("frozen curvature / theta2: truncated lower",w_lo,
      "retained upper",j_hi,"total lower",u_lo)
assert w_lo > -342 and j_hi < -1755 and u_lo > 465

# Allow width errors theta2*T in slope and theta2 in each curvature.
# The uniform third derivative bound then controls the entire interval.
E3=Z(124111421669376)
assert E3*T < 80*theta2_min
w_lower, j_upper, u_lower = -342-81, -1755+81, 465-81
assert 599+w_lower > 0 and 599+u_lower > 0
assert 601+Q(j_upper,2) < 0
print("conditional on width margins: truncated and total slopes stay positive;",
      "retained endpoint change <= ",601+Q(j_upper,2),"* theta2*T^2")
```
