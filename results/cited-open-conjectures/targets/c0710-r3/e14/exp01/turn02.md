```python
from fractions import Fraction
from math import prod
from sympy import primerange

K = 396**5
assert 54**8 <= 8*K < 55**8
primes = list(map(int, primerange(2, 200)))

def least_block(p, floor):
    v = 16 if p == 2 else p
    while v < floor:
        v *= p
    return v

# If b is odd and h is odd, A and C are odd. Since q | 8*b*h*A*C,
# 16 does not divide q. All 14 active blocks are odd and their product
# divides b*h*A*C, whose absolute value is at most K*b**6.
#
# If b is odd and h is even, write k=h//2 and divide the polynomial
# by 4 before the rational-root test. For R=U/V in lowest terms,
# U | abs(k*k-b*b*d*d), V | abs(b*b*e*e-k*k), and m/n=k*U/(b*V).
# Thus q <= 4*198**5*b**6, which is even smaller.
assert 8 * (4 * 198**5) == K

raw_survivors, final_survivors, too_large, checks = [], [], [], []
powers = []
for p in primes:
    b = p
    while b <= 54:
        powers.append((b, p))
        b *= p

print("b c_floor lower_product refined_upper")
for b, p in sorted(powers):
    # For even b, the primitive roots are odd and u,w are even,
    # hence the punctured 2-block is at least 8*b.
    c0 = least_block(p, 8*b if p == 2 else b)
    if c0 > 54:
        too_large.append(b)
        continue
    choices = sorted(least_block(t, c0) for t in primes if t != p)
    assert choices[12] < 200  # omitted primes cannot lower the product
    lower = c0 * prod(choices[:13])
    raw_upper = 8*K*b**6
    upper = raw_upper if p == 2 else K*b**6
    if lower <= raw_upper:
        raw_survivors.append(b)
        print(b, c0, lower, upper)
    if lower <= upper:
        final_survivors.append(b)
    checks.append((Fraction(lower, upper), b, lower, upper))

print("prime powers tested:", len(powers), "excluded by c_floor > 54:", too_large)
print("before parity:", raw_survivors, "after parity:", final_survivors)
ratio, b, lower, upper = min(checks)
print("closest refined comparison: b =", b, "lower =", lower,
      "upper =", upper, "ratio =", ratio)
```
