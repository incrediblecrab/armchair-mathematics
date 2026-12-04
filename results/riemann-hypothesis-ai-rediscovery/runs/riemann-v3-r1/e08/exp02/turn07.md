```python
from fractions import Fraction as F
from math import isqrt

# Find the sharp scalar shift using the floor integral, without any extra
# zeta samples. Write J(s) = integral_1^infty {x} x^(-s-1) dx. Then
# 4B(s) = (1/s - J(s)) + J(s)/s is the Mellin transform, with weight
# x^(-s-1) dx, of k(x) = 1-{x} + integral_1^x {u} du/u.
# Indeed the last integral transforms to J(s)/s by Fubini.
# 0 < k(x) <= 1+log x, so |B(s)| <= B(Re s) < B(1/2) for Re s > 1/2.
# The supremum is attained as a limit along the real axis. Thus the
# optimal shift allowed by the actual modulus is c* = -log B(1/2).

def ceildiv(a, b):
    return -((-a) // b)

T = 1 << 160
M = 256**2
L = U = 0
p = T
for n in range(1, M):
    q = isqrt((n + 1) * T*T)
    # Integral_n^(n+1) (x-n)x^(-3/2) dx
    # = 2/[sqrt(n+1)*(sqrt(n)+sqrt(n+1))^2].
    L += 2*T**4 // ((q+1) * (p+q+2)**2)
    U += ceildiv(2*T**4, q * (p+q)**2)
    p = q

# Tail with w=x^(-3/2). Let P_j(t)=BernoulliPolynomial_j(t)/j!.
# Integrating ({x}-1/2)w by parts three times on the unit intervals gives
# -w(M)/12 + w''(M)/720 - integral_M^infty P_4({x}) w'''(x) dx.
# P_4(t)=(t^2*(1-t)^2-1/30)/24 has |P_4| <= 1/720 on [0,1].
# Thus the last integral has modulus <= w''(M)/720.
r = isqrt(M)
tail_lo = F(1,r) - F(1,12*r**3)
tail_hi = tail_lo + F(1,96*r**7)
# 4B(1/2) = 2 + J(1/2).
bl = (2 + F(L,T) + tail_lo)/4
bu = (2 + F(U,T) + tail_hi)/4
assert 0 < bl <= bu < 1

def neglog(b):
    t = (1-b)/(1+b)
    n = 20
    partial = sum(2*t**(2*k+1)/(2*k+1) for k in range(n))
    return partial, partial + 2*t**(2*n+1)/((2*n+1)*(1-t*t))

cl, cu = neglog(bu)[0], neglog(bl)[1]
D = 10**17
for name, lo, hi in [("sup |B|", bl, bu), ("optimal shift c*", cl, cu)]:
    a = (D*lo.numerator)//lo.denominator
    b = ceildiv(D*hi.numerator, hi.denominator)
    print(f"{a}/{D} < {name} < {b}/{D}")

# From turn 4, K_128(c) is positive definite at 76816251/10^8.
# K_128(c*) exceeds it by a positive multiple of the Cauchy Gram matrix.
assert cu < F(76816251,10**8)
print("Even the sharp globally valid scalar shift gives no negative form through N=128.")
```
