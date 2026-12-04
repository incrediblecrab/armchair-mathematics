```python
from fractions import Fraction as Q
from math import comb, prod

# Same Hermite box and same stationary Gaussian comparison U as in turns 1-2.
# Change the equivalent H4 error norm to ||(k^2+|xi|^2)^2 what||_2.
k = 4
delta = Q(1, 2**20)
d = Q(1, 640)

# On support A>=L, ||(k^2+|xi|^2)^2 f||_2 <= G(L)||A^3 f||_2:
# expand (B+k^2-1)^2, with B=1+|xi|^2, using the turn-1 graph bounds.
def G(L, K, S):
    s = 1 + Q(6,L**2)
    assert S*S >= s and K*K > 21*s/L**2 and (K*K-21*s/L**2)**2 >= K*K*s
    return K/L + 2*(k*k-1)*S/L**2 + Q((k*k-1)**2,L**3)

low = 4*delta*G(4,Q(21,10),Q(6,5))
tail = G(8,Q(4,3),Q(21,20))
assert d > low and (d-low)**2 >= tail**2 * (1-(1-delta)**2)

# mu_j=(2pi)^(-3/2) int |zeta|^j |Uhat(zeta)| dzeta.
m1,m2 = Q(465,100000),Q(1,100)
assert m1**4 > Q(1,288)**4 * Q(22,7) and m2**4 > Q(8,216)**4/(64*3)
m3,m4,m5 = 5*m1,6*m2,35*m1

# x=|eta|, s=|zeta|, B=k^2+x^2, theta=angle(eta,zeta).
# Leray solenoidality supplies sin(theta) in BOTH linear terms.
# Expand (B+2xs cos(theta)+s^2)^2.  Use
# |sin cos|<=1/2, |sin cos^2|<=2/(3sqrt(3))<2/5,
# x/B<=1/(2k), x^2/B^2<=1/(4k^2), x/B^2<=1/(3k^3).
# For the commutator s^2 term use the sharper bound
# 4 sup(x^3/B^2) sup|sin cos^2| = 1/(2k).
comm = 2*m1 + Q(3,2*k)*m2 + Q(1,2*k*k)*m3 + Q(1,3*k**3)*m4
linear_product = m1 + m2/k + Q(12,5*k*k)*m3 + Q(2,3*k**3)*m4 + m5/k**4

# In the self-commutator the coefficients after absorbing the angle are
# 2, (2+8/5), 2, 1 for terms s^j x B^((4-j)/2), j=1..4.
# Their L2 convolution norms are bounded by interpolating j=1 and 4
# via Holder, then using L1*L2 Young at both endpoints.  The scaled
# L1 gradient embedding constant is 1/(8 sqrt(pi) k^(3/2)).
b = Q(79,1000)
assert b*b > Q(43,5)**2 / (64*3*k**3)

# Exact squared residual as in turn 1, replacing 1 in the norm by k^2.
moment = sum(comb(4,j)*k**(2*(4-j))*prod(range(1,2*j+4,2)) for j in range(5))
h,H = Q(37,1000),Q(293,1000)
assert comm + linear_product < b*(h+H)
assert (b*h*H)**2 > Q(moment,30*216**4)/Q(72,5)

# Thus e' <= b(e+h)(e+H).  For phi=(e+h)/(e+H) this gives
# phi' <= c phi.  The integrating factor (1-c*t/n)^n beats exp(-c*t)
# from below, so phi(t)*(1-c*t/n)^n <= phi(0) for 0<=t<=T.
c,T,n = b*(H-h),100,512
q = Q(263,2000)
assert 0 < 1-c*T/n and (1-c*T/n)**n > q
phi0 = (d+h)/(d+H)
assert q > phi0
cap = (H*phi0-h*q)/(q-phi0)
assert cap < 64
print("residual moment:",moment,"; linear coefficient <=",comm+linear_product)
print("same infinite-tail box; certified T =",T,"; scaled H4 error <=",cap)
```
