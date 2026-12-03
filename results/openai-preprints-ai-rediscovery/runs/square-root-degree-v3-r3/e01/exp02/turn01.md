```python
from fractions import Fraction as F
from math import comb

def expectation(n, h):
    return sum(F(comb(n, k), 2**n) * h(n - 2*k) for k in range(n + 1))

# Each row represents E[W q(W)] as sum_j a_j q(j) for odd q of degree <= d.
rows = [
    (7, 3, {3: F(7,8), 5: F(7,8)}),
    (8, 3, {4: F(7,5), 6: F(2,5)}),
    (9, 3, {5: F(9,5)}),
    (11, 5, {5: F(33,16), 11: F(1,16)}),
    (13, 7, {3: F(13*66,1344), 5: F(13*165,1344),
             9: F(13*32,1344), 11: F(13*3,1344)}),
]
for n, d, weights in rows:
    moments = []
    for r in range(1, d + 1, 2):
        lhs = expectation(n, lambda w: w**(r+1))
        rhs = sum(a * j**r for j, a in weights.items())
        assert lhs == rhs
        moments.append(lhs)
    bound = sum(weights.values())
    if d > 3:
        assert bound**2 < d
    print(f"n={n}, d={d}: even moments={list(map(str,moments))}, bound={bound}")

# Evaluation at 7 on the odd cubic space; this gives the endpoint constraint.
for r in (1, 3):
    assert 7**r == F(7,2) * (5**r - 3**r)

ratio10 = expectation(10, abs) / 10
assert ratio10 == F(comb(10,5),4**5) == F(63,256) < F(1,4)
print("E|W_10|/10 =", ratio10)
```
