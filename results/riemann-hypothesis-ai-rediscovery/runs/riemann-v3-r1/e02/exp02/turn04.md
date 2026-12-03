```python
import numpy as np
from fractions import Fraction as F

# Test a solver-free family at much larger N.  The integer coefficients
# a[k]/D approximate -mu(k)*(1-log(k)/log(N))/k and multiply (m mod k).
Nmax, D, Q = 65536, 1 << 36, 10**16
mu, J, primes = [0]*(Nmax+1), [0]*(Nmax+1), []
mu[1] = J[1] = 1
for n in range(2, Nmax+1):
    if not J[n]:
        primes.append(n)
        mu[n], J[n] = -1, n*n-1
    for p in primes:
        t = n*p
        if t > Nmax:
            break
        if n % p == 0:
            J[t] = J[n]*p*p
            break
        mu[t], J[t] = -mu[n], J[n]*(p*p-1)

# Deterministic integer log taper. Accuracy of the logarithm is not
# needed for the certificate: these operations DEFINE the coefficients.
def logcode(k):
    e = k.bit_length()-1
    z, h = k << (80-e), e << 32
    for b in reversed(range(32)):
        z = (z*z) >> 80
        if z >= 2 << 80:
            z >>= 1
            h += 1 << b
    return h

h = [0] + [logcode(k) for k in range(1, Nmax+1)]
def ceildiv(x, y):
    return -(-x//y)

for N in (512, 4096, 16384, 65536):
    V = max(1 << 18, 256*N)
    a = [0, 0] + [-mu[k]*((2*D*(h[N]-h[k])+k*h[N])//(2*k*h[N]))
                  for k in range(2, N+1)]
    assert D + sum(abs(t)*(k+1) for k,t in enumerate(a)) < 2**62
    r = np.full(V, -sum(a), dtype=np.int64)
    for k in range(2, N+1):
        if a[k]:
            r[k-1::k] += k*a[k]
    np.cumsum(r, out=r)
    r += D

    # Prefix certificate: exact single terms first, then bound each short
    # block using its largest weight and round |r|/D upwards to 14 bits.
    U = sum(ceildiv(Q*int(t)**2, D**2*m*(m+1))
            for m,t in enumerate(r[:8192], 1))
    l = 8193
    while l <= V:
        end = min(V+1, l+max(1, l//1024))
        v = (np.abs(r[l-1:end-1]) + (1 << 22)-1) >> 22
        if int(v.max())**2 * len(v) < 2**63:
            ss = int(v @ v)
        else:
            ss = sum(int(t)**2 for t in v)
        U += ceildiv(Q*ss, (1 << 28)*l*(l+1))
        l = end
    del r

    # Global period mean A of (r_m/D)^2. The covariance of m mod j
    # and m mod k is (gcd(j,k)^2-1)/12; expand gcd^2 using Jordan J_2.
    A12 = 3*(2*D-sum(t*(k-1) for k,t in enumerate(a)))**2
    A12 += sum(J[d]*sum(a[d::d])**2 for d in range(2, N+1))
    A = F(A12, 12*D**2)

    # Uniform interval bound: the residual's Fourier frequencies have
    # spacing >= 1/N^2. Majorize an interval of L integers by convolving
    # its extension by q-1 integers with a normalized q-point box, q=N^2.
    # This trapezoid has mass L+q-1 and off-diagonal Fourier magnitude
    # <= 1/(4*q*||x||^2). On either semicircle the j-th neighbor has
    # distance >= j/q, so each off-diagonal row sum is <= q using
    # sum 1/j^2 <= 2. Thus interval energy <= (L+2*q)*A by Parseval
    # and 2|uv| <= |u|^2+|v|^2. Partial summation gives the tail below.
    tail = A*(F(1,V+1) + F(2*N*N,(V+1)*(V+2)))
    E = F(U, Q) + tail
    print("N", N, "V", V, "prefix units 1e-16", U, "A12", A12,
          "tail upper units 1e-10", ceildiv(tail.numerator*10**10,tail.denominator),
          "E upper units 1e-10", ceildiv(E.numerator*10**10,E.denominator))
```
