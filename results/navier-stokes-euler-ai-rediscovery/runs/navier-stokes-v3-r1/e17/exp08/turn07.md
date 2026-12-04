```python
from sympy import Rational as Q

# Close the width margins for the viscosity-tuned R^3 packets.
# Each (n,A,D) represents terms with n leaves, centers |d|<=5n,
# support |xi-d|<=n*eps. A bounds the sum of absolute coefficients
# of both actual and frozen terms; eps*D bounds their differences.
# Per term the envelope is phi_eps^{*n}, of normalized L2 norm <=1.
# At J on a first jet (n<=2), each envelope is kept or deleted whole:
# distinct integer centers are >=1 apart and 4*eps<1. The outer J on
# the second jet disappears when tested against the initial velocity.

def L(u):  # -eta |xi|^2, 0<=eta<=1
    return [(n,36*n*n*A,n*n*(11*A+25*D)) for n,A,D in u]

def lam(u):  # |xi|
    return [(n,6*n*A,n*A+5*n*D) for n,A,D in u]

def B(u,v):
    # The bilinear divergence symbol has norm <=|xi| and differs
    # from that at d by <=2|xi-d| in bilinear operator norm.
    return [(n+m,6*(n+m)*A*C,(n+m)*(2*A*C+5*(D*C+A*F)))
            for n,A,D in u for m,C,F in v]

def pairing_error(u,v):
    return sum(D*C+A*F for n,A,D in u for m,C,F in v)

v = [(1,Q(9),Q(6))]  # 6 polarizations of norm sqrt(2), projection error <=eps each
h = L(v)+B(v,v)
g = L(h)+B(v,h)+B(h,v)
slope_err = 2*pairing_error(lam(v),h)
curv_err = 2*(pairing_error(lam(h),h)+pairing_error(lam(v),g))
print("absolute width-error coefficients for each slope and curvature:",slope_err,curv_err)

eps,T = Q(1,10**24),Q(1,10**14)
theta2_lo,theta1_lo = Q(1,64),Q(3,8)**6
assert 4*eps<1 and 16*theta1_lo>600*T
assert eps*slope_err < theta2_lo*T and eps*curv_err < theta2_lo

# Frozen overlaps: quadratic terms have factor 1, cubic theta1,
# quartic theta2 since <phi,phi^{*3}>=||phi*phi||_2^2 for even phi.
# eta=(16*theta1-600*theta2*T)/1728 is positive and <=theta1/108.
# Thus every actual initial slope lies in (599,601)*theta2*T.
# The E''' bound contributes <80*theta2 to curvature drift on [0,T].
assert 124111421669376*T < 80*theta2_lo
assert Q(70272,108) < Q(10304,5)
w_lo = -Q(8064,25)-Q(10304,540)
j_hi = -Q(8064,25)-Q(33996096,23725)
u_lo = w_lo+Q(1473288,1825)
assert w_lo>-342 and j_hi<-1755 and u_lo>465
w,j,u = -342-81,-1755+81,465-81
assert 599+w>0 and u>0 and 601+j<0
print("endpoint energy increments divided by theta2*T^2:")
print("truncated >",599+Q(w,2),"retained <",601+Q(j,2),"total >",599+Q(u,2))
```
