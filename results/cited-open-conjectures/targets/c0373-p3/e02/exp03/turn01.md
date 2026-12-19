```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb

# s is the exact floor of log2(B/(4M)); it certifies R_k >= 2^(2s+2).
print("m n floor_log2(B/(4M)) certified_exponent_for_R")
for m in range(3, 11):
    q, n = m*m, m**6
    M = comb(n + q - 1, q - 1)
    numerator, denominator = q**n, 4*M*(q-1)**n
    assert numerator >= denominator
    s = numerator.bit_length() - denominator.bit_length()
    if numerator < denominator << s:
        s -= 1
    assert denominator << s <= numerator < denominator << (s+1)
    print(m, n, s, 2*s+2)
    if m == 3:
        print("m=3: M =", M, "floor(B/(4M)) =", numerator // denominator)

# Independently compute the actual ratio at (729,3) from Gessel's determinant.
# h! [t^h] of one Bessel factor I_a(2t), or two factors I_a(2t)I_b(2t).
# The two-factor expression follows by Vandermonde convolution.
@cache
def coeff(h, orders):
    d = sum(orders)
    if h < d or (h-d) % 2:
        return 0
    j = (h-d)//2
    v = comb(h, j)
    return v if len(orders) == 1 else v * comb(h, j + orders[0])

def cumulative(n, k):
    terms = Counter()
    for p in permutations(range(k)):
        inv = sum(p[i] > p[j] for i in range(k) for j in range(i+1, k))
        terms[tuple(sorted(abs(i-p[i]) for i in range(k)))] += (-1)**inv
    h = 2*n
    total = 0
    for orders, weight in terms.items():
        if not weight:
            continue
        if k <= 2:
            v = coeff(h, orders)
        else:
            left, right = orders[:2], orders[2:]
            v = sum(comb(h, j) * coeff(j, left) * coeff(h-j, right)
                    for j in range(sum(left), h-sum(right)+1, 2))
        total += weight*v
    u, rem = divmod(total, comb(h, n))
    assert rem == 0
    return u

assert [cumulative(5, k) for k in range(1, 5)] == [1, 42, 103, 119]
n = 729
u1, u2, u3, u4 = (cumulative(n, k) for k in range(1, 5))
assert u1 == 1 and u2 == comb(2*n, n)//(n+1)
a, b, c = u2-u1, u3-u2, u4-u3
assert min(a, b, c) > 0 and b*b >= 4*a*c
print("exact floor(P[729,3]^2 / (P[729,2]*P[729,4])) =", b*b//(a*c))

# Integer base and induction-step checks for 2*q^3 < (5/2)^q for all q >= 9.
assert 2*9**3 * 2**9 < 5**9 and 2*10**3 < 5*9**3
print("uniform bound: base q=9 and induction multiplier both pass")
```
