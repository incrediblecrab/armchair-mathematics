```python
from fractions import Fraction
from importlib.util import find_spec
from ctypes.util import find_library

n, M, J = 262400, 16384, 128
h = M // 2

# In every M-step block away from n, at least h factorial-weight
# ratios are <= n/(n+h); all remaining ratios are <= 1.
rho = Fraction(n, n+h)**h
alias = 2*rho/(1-rho)
b = alias.denominator.bit_length() - alias.numerator.bit_length()
if alias >= Fraction(1, 2**b):
    b -= 1
assert alias < Fraction(1, 2**b)
print("total normalized alias error < 2^-%d" % b)

# The omitted angles start at t=J+1. Sine increases up to t=M/2.
# Use 3.14 < pi < 4 and sin(x) >= x-x^3/6 at the first omitted angle.
u = Fraction(J+1, M)
s = Fraction(314,100)*u - (4*u)**3/6
assert s > 0
# Stirling: n! exp(n)/n^n < 3 sqrt(n) < 3*513.
# The difference of two determinants costs a factor of two.
# log(2)<7/10, so exp(-n*s^2) < 2^(-floor(10*n*s^2/7)).
d = int(10*n*s*s/7) - (2*3*513).bit_length()
print("total normalized omitted-angle error < 2^-%d" % d,
      "using angles t=0,...,%d and conjugates" % J)

print("interval/arbitrary-precision backends:",
      {p: bool(find_spec(p)) for p in ("flint", "gmpy2", "mpmath")})
print("native arithmetic libraries:",
      {p: find_library(p) for p in ("flint", "arb", "mpfr", "mpc", "gmp")})
```
