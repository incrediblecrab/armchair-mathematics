```python
from fractions import Fraction as F
from math import isqrt

# Normalize the cube equation to R^3 = V (scalar rescaling restores -a_0^2).
# Check the window estimate independently by enumerating every cyclic start.
for h in (1, 2, 3):
    n = 3**h
    def cost(i):
        c = 3
        while i % 3 == 0:
            i //= 3
            c *= 3
        return c
    interior = [cost(i) for i in range(1, n)]
    assert sum(interior) == 2*h*n and max(interior) == n
    for s in (-2*n, 0, n-1, n, n+1, 3*n):
        w = interior + [s]
        prefix = [0]
        for c in w+w:
            prefix.append(prefix[-1]+c)
        rho = F(sum(w), n)
        for l in range(1, n):
            cheapest = min(prefix[i+l]-prefix[i] for i in range(n))
            amp = (l-F(1,3))*rho - cheapest
            k = n-l
            assert amp >= max(n,s) - (k+F(1,3))*rho
            assert amp >= n - (k+F(1,3))*(2*h+1)
            if s >= n:
                assert cheapest == prefix[l] and amp <= s

# Product of all n normalized Fourier magnitudes >= 3^((n-1)/2)/n^n:
# sum_j omega^k_j xi^j = ((1-omega)/(1-xi))*(1+(1-xi)*algebraic_integer).
# The relative norm of the second factor is a nonzero Eisenstein integer.
# Each magnitude <= 1, so at least one of the last d has log2 magnitude
# >= -loss/d. Use 3^5 < 2^8 to make loss an exact rational upper bound.
assert 3**5 < 2**8
for h in (2, 4, 6, 8, 10, 12, 16):
    n = 3**h
    loss = F(8,5)*(h*n-(n-1)//2)
    def certificate(M, rho):
        q = loss/rho
        d0 = isqrt(q.numerator//q.denominator)
        return max(M-(d+F(1,3))*rho-loss/d
                   for d in {max(1,min(n-1,d0)), max(1,min(n-1,d0+1))})
    universal = certificate(n, 2*h+1)
    natural = certificate(3*n, 2*h+3)
    print("n =", n, "certified floor lower bounds on log2 ||R||:",
          "all nonzero wraps", universal//1, "natural wrap", natural//1)
```
