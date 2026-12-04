```python
from fractions import Fraction as Q
from math import prod

# Improve the certificate for the SAME box by estimating the two linearized
# terms separately in Fourier space, with the unitary Fourier transform.
# eta is the error frequency, s the magnitude of the Gaussian frequency,
# B = 1+|eta|².  The four terms bounding |B(eta+zeta)²-B²| are
# 4 B |eta| s, (2 B+4 |eta|²)s², 4 |eta| s³, s⁴.
# After multiplication by |eta|/B² their coefficients are <= 4,7/3,1,1/3.
# The odd maxima x/(1+x²)^2 and x³/(1+x²)^2 equal 3sqrt(3)/16.
assert Q(27,256) < Q(1,9)

# mu[k]=(2pi)^(-3/2) int |zeta|^k |Uhat(zeta)| dzeta.
# mu1=3*pi^(1/4)/864, mu2=8/(216*2^1.5*pi^(1/4)),
# mu3=5 mu1, mu4=6 mu2. Use only 3 < pi < 4.
m1,m2 = Q(1,200),Q(1,100)
assert Q(3,864)**4 * 4 < m1**4
assert Q(8,216)**4 / (64*3) < m2**4
comm = 4*m1 + Q(7,3)*m2 + 5*m1 + 6*m2/3

# For (w.grad)U, use the same polynomial plus its constant term B².
# For s^0, s^1 use Gaussian L¹ moments; for s^2,s^3,s^4 place
# the Gaussian in L² and the indicated weighted Fourier error in L¹.
# Relative to ||w||H4 the L¹ constants including (2pi)^(-3/2)
# for 1, |eta|, |eta|², B are c,c,sqrt(5)c,sqrt(8)c, c=1/(8sqrt(pi)).
c,c2,cB = Q(73,1000),Q(162,1000),Q(205,1000)
assert c*c > Q(1,64*3) and c2*c2 > Q(5,64*3) and cB*cB > Q(8,64*3)
def gaussian_l2_sq(k):
    return Q(2,3*216**2) * Q(prod(range(1,2*k+4,2)), 2**(k+1))
n3,n4,n5 = Q(30,1000),Q(69,1000),Q(175,1000)
assert all(n*n > gaussian_l2_sq(k) for k,n in [(3,n3),(4,n4),(5,n5)])
product = m1 + 2*m2 + (2*cB+4*c2)*n3 + 4*c*n4 + c*n5
a,b,r = Q(9,50),Q(11,10),Q(1,7800)
assert comm+product < a
# Self-commutator: the binomial expansion of (sqrt(B)+s)^4-B²
# costs 4+6+4+1=15 copies of c by interpolation of the endpoint monomials.
assert 15*c < b
assert r*r > Q(14868,30*216**4)/Q(72,5)

# y=e+r/a, y' <= a*y+b*y². Uniform on the full infinite-tail box.
d,T=Q(1,4096),28
assert (1-a/64)**(-64*T) < 156
y0=d+r/a
den=1-(b/a)*y0*155
assert den>0
cap=156*y0/den
assert cap<2
print("linear coefficient <",comm+product,"<",a,
      "; T =",T,"; y upper bound =",cap)
```
