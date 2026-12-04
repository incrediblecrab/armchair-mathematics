```python
from fractions import Fraction as Q
from math import factorial
from mpmath import iv

iv.dps = 265
R, C = iv.mpf, iv.mpc
N, M = 256, 256
H = 2 * iv.pi / iv.log(2)
assert H < 10
alpha = Q(3, 4)

def interval(q):
    q = Q(q)
    return R(q.numerator) / q.denominator

bern = [Q(1, 6), Q(-1, 30), Q(1, 42), Q(-1, 30),
        Q(5, 66), Q(-691, 2730), Q(7, 6), Q(-3617, 510)]
q = len(bern)
bc = [interval(b / (factorial(2*k) * M**(2*k-1)))
      for k, b in enumerate(bern, 1)]

# Euler--Maclaurin for sum_{n=M}^infty n^{-s}, with M^{-s} factored out.
def correction(s):
    v = M / (s - 1) + interval(Q(1, 2))
    rising = s
    for k, b in enumerate(bc, 1):
        v += rising * b
        if k < q:
            rising *= (s + (2*k-1)) * (s + 2*k)
    return v

phase = []
for n in range(1, M+1):
    theta = -H * iv.log(n)
    phase.append(C(iv.cos(theta), iv.sin(theta)))
inv2 = [R(1) / (n*n) for n in range(1, M+1)]
weights = inv2.copy()
y0, y1 = [], []
for j in range(1, N+1):
    sigma = 2*j
    z0 = sum(weights[:-1], R(0)) + weights[-1] * correction(R(sigma))
    z1 = (sum((phase[k] * weights[k] for k in range(M-1)), C(0))
          + phase[-1] * weights[-1] * correction(C(sigma, H)))
    # sup |B_{2q}({x})| <= |B_{2q}|, and |(s)_{2q}| <= (sigma+10+2q)^{2q}.
    err = interval(abs(bern[-1]) * (sigma+10+2*q)**(2*q) /
                   (factorial(2*q) * (sigma+2*q-1) * M**(sigma+2*q-1)))
    e = R([-1, 1]) * err
    y0.append(1 / ((z0 + e) * sigma))
    y1.append(C(1) / ((z1 + C(e, e)) * sigma))
    weights = [x*t for x, t in zip(weights, inv2)]

# Outward integer bounds in units of 10^-12, without float conversion.
def bounds(x):
    def floor_ep(t):
        sign, mant, exp, _ = t
        m = -int(mant) if sign else int(mant)
        return m << exp if exp >= 0 else m >> -exp
    lo, hi = (x*10**12)._mpi_
    return (floor_ep(lo), floor_ep(hi)+1)

# D_{ni} = prod_{k<n}(i+k-alpha) / prod_{k<=n,k!=i}(i-k), one-based.
# The partial fractions of the nth half-plane basis function have
# coefficients sqrt(2*p_n)*D_{ni}. Hence K_N is the sum of the row Grams.
A, B, D = R(0), C(0), R(0)
first = Q(1)
print("N; 10^12 times: lambda_min, K00, K11, energy((1,-1)/sqrt(2))")
for n in range(1, N+1):
    coef = first
    u, v = R(0), C(0)
    for i in range(1, n+1):
        c = interval(coef)
        u += y0[i-1] * c
        v += y1[i-1] * c
        if i < n:
            coef *= -(n-i)*(i+n-alpha) / (i*(i+1-alpha))
    first *= -(n+1-alpha)/n
    scale = interval(2*(2*n-alpha))
    A += scale * u**2
    B += v * (scale * u)
    D += scale * (v.real**2 + v.imag**2)
    if n & (n-1) == 0:
        disc = (A-D)**2 + 4*(B.real**2 + B.imag**2)
        lam = (A+D-iv.sqrt(disc))/2
        print(n, bounds(lam), bounds(A), bounds(D), bounds((A+D-2*B.real)/2))
```
