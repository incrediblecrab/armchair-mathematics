```python
from collections import Counter
from functools import cache
from itertools import permutations, product

# Independent check of the six-variable witness using the tableau weights
# in (2.21)-(2.23), evaluated at Hall-Littlewood parameter -4.
lam = (10, 8, 6, 4, 2)
mu = (6, 6, 6, 4, 4, 4)
delta = (5, 4, 3, 2, 1, 0)
target = tuple(x + y for x, y in zip(mu, delta))

@cache
def strips(shape, size):
    # Remove the horizontal strip filled by the largest letter.
    rows = len(shape)
    choices = [range(lo, hi + 1) for lo, hi in zip(shape[1:] + (0,), shape)]
    result = []
    for old in product(*choices):
        if sum(shape) - sum(old) != size:
            continue
        weight = 1
        for r, j in enumerate(old):
            if j == 0 or shape[r] == j:
                continue
            # The right neighbor of (r,j) is new, while (r,j) is old.
            # A new box below in column j suppresses this factor.
            if any(old[s] < j <= shape[s] for s in range(r + 1, rows)):
                continue
            leg_lt = sum(old[s] >= j for s in range(r + 1, rows))
            weight *= 1 - (-4)**(leg_lt + 1)
        result.append((tuple(v for v in old if v), weight))
    return result

@cache
def monomial(shape, content):
    if not content:
        return int(not shape)
    if len(shape) > len(content) or shape[0] < content[0]:
        return 0
    return sum(weight * monomial(old, content[:-1])
               for old, weight in strips(shape, content[-1]))

# Multiply P by the Schur denominator A_delta. Only s_mu contributes
# to the coefficient of the strictly decreasing exponent mu+delta.
weights = Counter()
for d in permutations(delta):
    alpha = tuple(x - y for x, y in zip(target, d))
    if min(alpha) < 0:
        continue
    inversions = sum(d[i] < d[j] for i in range(6) for j in range(i+1, 6))
    content = tuple(sorted((v for v in alpha if v), reverse=True))
    weights[content] += (-1)**inversions

value = sum(sign * monomial(lam, content) for content, sign in weights.items() if sign)
print("Tableau computation from (2.21)-(2.23): [s_mu] P_lambda(-4) =", value)
print("Alternant polynomial evaluated at t=4:", 4**8 + 2*4**9 + 3*4**10 - 4**11)
assert value == -458752
```
