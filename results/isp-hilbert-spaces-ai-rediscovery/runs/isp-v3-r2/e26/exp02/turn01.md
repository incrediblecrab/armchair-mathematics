```python
from fractions import Fraction
from collections import Counter

# v = sqrt(27/2) * h. Indices are in the tail, not the original head.
def h(a):
    return (1, -2, 1)[(a // 27) % 3] if a % 27 == 13 else 0

assert all(h(-1-a) == h(a) for a in range(81))
print("squared Haar norm:", Fraction(27, 2*81) * sum(h(a)**2 for a in range(81)))

# A product of q normalized tail weights is sign * lambda_m**exponent.
# Only call on paths with a tagged endpoint: for q <= 13 none crosses -1 mod 27.
def path(a, q):
    sign, exponent = 1, 0
    for b in range(a+1, a+q+1):
        assert b % 27 != 0
        power, u = 1, b
        while u % 3 == 0:
            power, u = 3*power, u//3
        sign *= 1 if u % 3 == 1 else -1
        exponent += power-1
    return sign, exponent

for q in range(14):
    mixed = [Counter(), Counter()]
    for a in range(81):
        if h(a):
            for side, start in enumerate((a, a-q)):
                s, e = path(start, q)
                mixed[side][e] += s*h(a)
    assert all(all(c == 0 for c in col.values()) for col in mixed)
    if q:
        assert all(h(a)*h(a+q) == 0 for a in range(81))
    if q <= 7:
        print("shift", q, "outgoing/incoming path monomials at center:",
              path(13,q), path(13-q,q), "both mixed pairings zero")
```
