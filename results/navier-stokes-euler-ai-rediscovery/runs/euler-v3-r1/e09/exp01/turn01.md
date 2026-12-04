```python
from fractions import Fraction as Q
from math import comb, prod

# Nonzero stationary *approximation* U = (-x₂,x₁,0)π^(-3/4)exp(-|x|²/2)/216.
# The vector Hermite mode before division by 216 has L² norm 1 and A-eigenvalue 6.
def chi3_moment(k):
    return prod(range(1, 2*k + 2, 2))

def mode_H_sq(s):
    return Q(2, 3) * sum(comb(s, j) * Q(chi3_moment(j+1), 2**(j+1))
                         for j in range(s+1))

# Squared H⁴ norm of the Leray-projected convective residual before scaling:
# moment / [30 (2π)^(3/2)]. The angular average of sin²θ cos²θ is 2/15.
moment = sum(comb(4, j) * chi3_moment(j+1) for j in range(5))
print("mode H4², H5² and residual moment:", mode_H_sq(4), mode_H_sq(5), moment)

# B=1+|ξ|². Integration by parts gives ||Bf||² ≤ ||Af||²+6||f||² and
# ||B²f||² ≤ ||B²f|| ||BAf|| + 21||Bf||².
# On spectral support A≥L, the resulting bound for ||B²f||/||A²f||
# is the positive root of X² - sqrt(s) X - 21s/L² = 0, s=1+6/L².
def graph_bound(L, K):
    s = 1 + Q(6, L**2)
    q = K*K - 21*s/L**2
    return q > 0 and q*q > K*K*s

assert graph_bound(4, Q(21,10)) and graph_bound(8, Q(4,3))

# In the 12-dimensional vector subspace A≤6, use an orthonormal eigenbasis
# starting with the swirl mode. Box in A³-weighted coordinates:
# first coordinate in [1-δ,1], remaining coordinates in [-δ,δ].
# Low weighted error ≤ sqrt(12)δ < 4δ. All admissible normalized tails
# have weighted norm ≤ sqrt(1-(1-δ)²). Leray projection contracts H⁴.
delta = Q(1, 2**20)
d = Q(1,4096)
low = Q(21,10) * delta
assert d > low and (d-low)**2 > (1-(1-delta)**2) * (Q(4,3)/8)**2

# Whole-space Fourier commutator/product estimates give
# e' ≤ (6/sqrt(π)) ||U||H5 e + (4/sqrt(π)) e² + ||residual||H4.
a, b, r = Q(9,10), Q(7,3), Q(1,7500)
assert a*a > Q(36, 3*216**2) * mode_H_sq(5)
assert b*b > Q(16,3)
assert r*r > Q(moment, 30*216**4) / Q(72,5)  # (2π)^(3/2) > 6 sqrt(6) > 72/5

# y=e+r/a satisfies y' ≤ ay+by². Its Bernoulli majorant uses exp(aT);
# exp(x) ≤ 1/(1-x) for 0≤x<1 gives an entirely rational endpoint test.
T = 7
y0 = d + r/a
assert (1-a/64)**(-64*T) < 600
den = 1 - (b/a)*y0*(600-1)
assert den > 0
cap = 600*y0/den
assert cap < Q(2,3)
print("T =", T, "; uniform upper bound for e(T)+r/a:", cap)
```
