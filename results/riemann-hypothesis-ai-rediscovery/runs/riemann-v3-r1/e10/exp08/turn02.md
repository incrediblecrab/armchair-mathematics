```python
from fractions import Fraction as Q
from math import factorial

# Exact lower bound for the proposed form divided by C(0), for any
# nonzero real f supported on an interval of length L = log(6).
# For 0 <= x <= 2, terms after degree 13 have successive ratio <= x/14.
def exp_bounds(x):
    assert 0 <= x <= 2
    p = sum(x**j / factorial(j) for j in range(13))
    return p, p + x**13 / factorial(13) / (1 - x/14)

def exp_upper(x):
    return exp_bounds(x)[1]

assert exp_upper(Q(179,100)) < 6 < exp_bounds(Q(180,100))[0]
assert exp_upper(Q(1386,1000)) < 4

# |C(v)| <= C(0). Thus the normalized archimedean integrand is
# at least min(Fminus(v), Fplus(v))/v, where
# Fminus = exp(-3v/4)*(exp(-v/4) + exp(v) - 2),
# Fplus  = exp(-v) + 2*exp(-3v/4) - exp(v/4).
# Fminus/v >= exp(-3v/4)*(3/4 + v/2) by Taylor's inequality.
# Fplus is decreasing, so on [l,r] its numerator is bounded at r.
arch_lower_units = 0
for j in range(180):
    l, r = Q(j,100), Q(j+1,100)
    e = 1 / exp_upper(3*r/4)
    minus = e*(Q(3,4) + l/2)
    num = 1/exp_upper(r) + 2*e - exp_upper(r/4)
    assert l > 0 or num >= 0
    plus = num/(r if num >= 0 else l)
    bound = min(minus, plus)
    if j == 179:
        bound = min(0, bound)  # Only part of this cell lies below L.
    arch_lower_units += (bound * (r-l) * 10**6).__floor__()

# The tail from L to infinity is nonnegative. At each prime power
# n=p^k<L's exponential, the worst normalized contribution is -n^(-3/4)/k.
prime_upper = Q(0)
for n, k, b in [(2,1,595), (3,1,439), (4,2,354), (5,1,300)]:
    u = Q(b,1000)
    assert u**4 * n**3 > 1
    prime_upper += u/k

arch_lower = Q(arch_lower_units, 10**6)
lower = Q(1386,1000) + arch_lower - prime_upper
assert lower > Q(1,5)
print("archimedean lower bound, omitting positive tail:", arch_lower)
print("prime-power upper bound:", prime_upper)
print("certified lower bound for form / C(0):", lower)
```
