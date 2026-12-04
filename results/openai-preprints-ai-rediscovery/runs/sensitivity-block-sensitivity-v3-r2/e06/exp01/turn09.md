```python
from collections import Counter
from fractions import Fraction

# A nonzero fourth mixed derivative means every parallel 4-face has odd weight.
# Record its internal edge count b and its maximum internal sensitivity h.
# An outside derivative remote from the four directions is constant on the face,
# so at most 4-h remote directions can cross there.
profiles = Counter()
for mask in range(1 << 16):
    if mask.bit_count() % 2 == 0:
        continue
    star = [
        sum(((mask >> x) ^ (mask >> (x ^ (1 << q)))) & 1 for q in range(4))
        for x in range(16)
    ]
    b, h = sum(star) // 2, max(star)
    profiles[b, h] += 1
assert sum(profiles.values()) == 32768
print("h, minimum b, number of minimizers")
for h in sorted({h for b, h in profiles}):
    b = min(b for b, t in profiles if t == h)
    print(h, b, profiles[b, h])
assert all(4 * (4 - h) <= b - 4 for b, h in profiles)

# e_i = 8 Pr[D_i f=1] - 1. For a relevant quartic coordinate e_i >= 0.
# Each graph neighbor j has Pr[D_j D_i f=1] >= 1/4. Exactly half of that
# support has D_i f=1. At an i-crossing at most six such j can occur.
# Hence deg(i) <= 6(1+e_i), without assuming minimum weight.
#
# For a quartic monomial Q, all six pairs in Q are graph edges. Thus its
# closed neighborhood has size <= sum_{i in Q} deg(i) - 8.
# Mean b on its parallel faces is 4+e(Q). The face inequality above gives
# |remote|/8 <= E[4-h] <= e(Q)/4. Consequently N <= 16+8e(Q).
for N in range(30, 33):
    E = 32 - N                  # upper bound on the total excess
    L = Fraction(N - 16, 8)     # lower bound on e(Q) for every quartic Q
    print(f"N={N}: total <= {E}, each Q >= {L}, outside Q <= {E-L}")
    if L > E:
        continue
    # Some coordinate i of a fixed Q has e_i >= L/4. It must occur in every
    # quartic monomial. Every variable must occur in some quartic monomial:
    # otherwise its nonzero degree-<=2 derivative gives e_j >= 1 outside Q.
    assert L / 4 > E - L
    assert 1 > E - L
    # Therefore i neighbors all other relevant variables, which is impossible.
    assert N - 1 > 6 * (1 + E)
```
