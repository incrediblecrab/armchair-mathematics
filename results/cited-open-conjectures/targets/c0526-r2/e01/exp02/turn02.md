```python
from fractions import Fraction as F
from math import factorial

def r(n):
    return (n - 2) // 2

def lower(n):
    return F(factorial(n) * 2**n, 14 * 5**n)

# From (5.4), (5.30), (6.1), (7.1), (7.3)-(7.4), using pi^2 < 10.
prefactor = F(16 * 47, 1000 * 10) * F(531440, 531441)
print("prefactor minus 1/14:", prefactor - F(1, 14))
assert prefactor > F(1, 14)

# pi*tan(j*pi/(2N)) < (5j/N)/(1-5j^2/(4N^2)), j=1,2,3,
# by sin(u)<=u, cos(u)>=1-u^2/2. The bound decreases with N.
def s_bound(N, j):
    return F(20*j*N, 4*N*N - 5*j*j)

print("odd central s bound from n=11:", s_bound(12, 1))
print("outer of two nearest nonnegative extrema, bound from n=30:", s_bound(31, 3))
assert s_bound(12, 1) < F(1, 2) and s_bound(31, 3) < F(1, 2)

for n in (11, 12):
    target = F(r(n)+1, 2)**r(n)
    print("base n, lower/rounding-target:", n, lower(n)/target)
    assert lower(n) > target

# Stronger top-only certificate: once lower(n) >= (2r)^r, q=ceil(top^(1/r))
# satisfies q>=2r. Then r*q^(r-1) <= (q-1)^r < top by Bernoulli.
# The central sign change at positive s<1/2 supplies a root xi<1,
# so gamma[r-1]/top = sum_i 1/xi_i > 1.
for parity in (0, 1):
    n = next(n for n in range(30+parity, 129, 2) if lower(n) >= (2*r(n))**r(n))
    ratio = lower(n) / (2*r(n))**r(n)
    print("parity, induction base n, r, floor(10000*lower/(2r)^r):",
          parity, n, r(n), (10000*ratio)//1)

# In the n -> n+2 induction for (2r)^r, the target multiplier is
# 2(r+1)(1+1/r)^r < 6(r+1) <= 3n. Check lower's multiplier
# 4(n+1)(n+2)/25 exceeds 3n forever by shifting n = 30+v.
a = 30
coeffs = [4*(a+1)*(a+2)-75*a, 8*a+12-75, 4]
print("25*(lower multiplier - 3n), ascending coefficients in n-30:", coeffs)
assert min(coeffs) > 0
```
