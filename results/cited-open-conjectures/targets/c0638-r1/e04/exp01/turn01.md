```python
from math import factorial
from importlib.util import find_spec
from ctypes.util import find_library
from mpmath import iv
from mpmath.libmp import to_int, round_floor, round_ceiling

print("arithmetic backends:", {p: find_spec(p) is not None for p in ("flint", "gmpy2")},
      {p: find_library(p) for p in ("flint", "arb", "mpfr")}, flush=True)

m = 4
t0, n = m**3, m**6
S = (-6, -4, -2, -1, 1, 2, 4, 6)
K = [2*t0 + s*m for s in S]
J = sorted({k+h for k in K for h in (-2, -1, 0, 1)})
wanted = set(J)
N, R = 16*t0, 72
assert n % N == 0
iv.dps = 420
I = iv.mpf
Z = iv.mpc
scale = 10**32

# N equally spaced samples of F_j on |z|=n, normalized by n!/(N n^n).
# The full sum is a_{n,j} plus nonnegative aliases. The first upper alias
# is <= exp(-N(N+1)/(2(n+N))); the first lower one is
# <= exp(-N(N-1)/(2n)). Subsequent block ratios only decrease.
# For t0>=64 the sum of both geometric bounds is < 2^-140.
# By (2.9), (Stirling) n! e^n/n^n < 3*t0, an omitted sample at
# distance r from 0 contributes <= (3/16)*exp(-r^2/64).
# Summing both tails r>=73 costs < 2^-118.
err = I(2)**-112
weight = I(factorial(n)) / (N * n**n)
summed = {j: I(0) for j in J}

L = 10*t0
tail = 2*I(n)**(L+1) / factorial(L+1)**2
box = iv.mpf([-1, 1])*tail
series_error = Z(box, box)

def cis(x):
    return Z(iv.cos(x), iv.sin(x))

for r in range(R+1):
    theta = 2*iv.pi*r/N
    t = t0*cis(theta/2)
    z = t*t
    u = v = Z(1)
    for ell in range(L, 0, -1):
        u = 1 + z*u/(ell*ell)
        v = 1 + z*v/(ell*(ell+1))
    u += series_error                  # I_0(2t)
    v += series_error                  # I_1(2t)/t

    prev, beta = Z(1), t*v/u
    norm, det = u, Z(weight)
    # e^(-i*n*theta)=1 exactly because N divides n.
    for j in range(1, J[-1]+1):
        det *= norm
        if j in wanted:
            summed[j] += (1 if r == 0 else 2)*det.real
        if j != J[-1]:
            q = 1-beta*beta
            norm *= q
            prev, beta = beta, (j/t)*beta/q-prev

def outward(x):
    a, b = (x*scale)._mpi_
    return to_int(a, round_floor), to_int(b, round_ceiling)

A = {j: outward(summed[j] + iv.mpf([-1, 1])*err) for j in J}
print("n =", n, "; cumulative endpoints have denominator", scale)
for s, k in zip(S, K):
    a = [A[j] for j in range(k-2, k+2)]
    p = [(b[0]-c[1], b[1]-c[0]) for c, b in zip(a, a[1:])]
    print("s,k =", s, k, "CDF bounds =", a)
    if min(x for x, y in p) <= 0:
        print("unresolved mass; refine", flush=True)
        continue
    (xl, xu), (yl, yu), (zl, zu) = p
    lo, hi = yl*yl-xu*zu, yu*yu-xl*zl
    print("gap numerator over 10^64 =", (lo, hi),
          "; relative gap bounds over 10^15 =",
          (10**15*(yl*yl-xu*zu)//(yl*yl),
           -((-10**15*(yu*yu-xl*zl))//(yu*yu))), flush=True)
```
