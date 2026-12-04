```python
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

def occupations(r, d):
    if d == 1:
        yield (r,)
    else:
        for i in range(r + 1):
            for tail in occupations(r - i, d - 1):
                yield (i,) + tail

def bump(a, i, s):
    return tuple(n + s * (k == i) for k, n in enumerate(a))

def words(a):
    return factorial(sum(a)) // prod(map(factorial, a))

# Test every matrix unit |S_a><S_b|, where S_a is the unnormalized
# sum of all words with occupation a. No sphere sampling or floats.
for d, r in [(2, 1), (2, 5), (3, 3), (4, 3)]:
    occ = list(occupations(r, d))
    D = comb(d + r - 1, r)
    checked = 0
    for a, b, i, j in product(occ, occ, range(d), range(d)):
        pos, neg = bump(b, i, 1), bump(a, j, 1)
        haar = (Fraction(factorial(d - 1) * prod(map(factorial, pos)),
                         factorial(d + r)) if pos == neg else 0)
        prepared = D * words(a) * words(b) * haar
        ai, bj = bump(a, i, -1), bump(b, j, -1)
        marginal = words(ai) if ai == bj and min(ai) >= 0 else 0
        identity_term = words(a) if a == b and i == j else 0
        assert prepared == Fraction(r * marginal + identity_term, r + d)
        checked += 1
    print(f"d={d}, r={r}: all {checked} coefficients agree exactly")
```
