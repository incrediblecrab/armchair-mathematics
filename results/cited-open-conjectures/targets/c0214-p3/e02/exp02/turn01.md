```python
from fractions import Fraction
from math import comb, factorial
import numpy as np

mu = (7, 4, 0, 0, 0)
bounds = (41, 24, 7, 5, 3)
shape = tuple(b - m + 1 for m, b in zip(mu, bounds))
coords = np.ogrid[tuple(slice(m, b + 1) for m, b in zip(mu, bounds))]
valid = np.ones(shape, dtype=bool)
for upper, lower in zip(coords, coords[1:]):
    valid &= (upper > lower) | (lower == 0)

keys = [(s, a) for s in range(12, 33) for a in range(s // 2 + 1)]
outer = {(s, a): (9 + s - a, 8 + a, 7, 5, 3) for s, a in keys}
indices = tuple(np.array([outer[key][i] - mu[i] for key in keys]) for i in range(5))
assert valid[indices].all()
D = 53
A = np.zeros(shape, dtype=object)
A[(0,) * 5] = 1
values = []
for k in range(D + 2):
    values.append(A[indices].tolist())
    if k <= D:
        for axis in range(5):
            A = A.cumsum(axis=axis)
        A[~valid] = 0

# basis[j] is the integer coefficient vector of D! * binom(t,j).
scale = factorial(D)
basis = []
falling = [1]
for j in range(D + 1):
    basis.append([b * (scale // factorial(j)) for b in falling])
    falling = [x - j * y for x, y in zip([0] + falling, falling + [0])]

linear = {}
parity = {}
chains = {}
first_linear = first_any = None
positive = zero = negative = 0
for key, sample in zip(keys, zip(*values)):
    s, a = key
    d = sum(outer[key]) - sum(mu)
    assert d == 21 + s
    row = list(sample[:d + 1])
    C = []
    while row:
        C.append(row[0])
        row = [y - x for x, y in zip(row, row[1:])]
    assert C[0] == 0 and C[1] == 1 and min(C[1:]) > 0
    assert sum(comb(d + 1, j) * c for j, c in enumerate(C)) == sample[d + 1]
    chains[key] = C
    odd = sum(Fraction(C[j], j) for j in range(1, d + 1, 2))
    even = sum(Fraction(C[j], j) for j in range(2, d + 1, 2))
    parity[key] = odd, even
    linear[key] = odd - even
    if even > odd and first_linear is None:
        first_linear = key

    coeff = [0] * (d + 1)
    for j, c in enumerate(C):
        for m, b in enumerate(basis[j]):
            coeff[m] += c * b
    assert coeff[0] == 0 and Fraction(coeff[1], scale) == odd - even
    assert sum(coeff) == scale  # exactly one filling with one label
    for m, n in enumerate(coeff[1:], 1):
        positive += n > 0
        zero += n == 0
        negative += n < 0
        if n < 0 and first_any is None:
            first_any = (key, m, Fraction(n, scale))

print("endpoints:", len(keys), "nonconstant coefficients (+,0,-):", positive, zero, negative)
print("linear signs (+,0,-):", *(sum((x > 0) - (x < 0) == h for x in linear.values()) for h in (1, 0, -1)))
print("s | signs of successive changes in odd-even as a increases | minimizing a")
for s in range(12, 33):
    v = [linear[s, a] for a in range(s // 2 + 1)]
    print(s, ''.join('+' if y > x else '-' if y < x else '=' for x, y in zip(v, v[1:])),
          [a for a, x in enumerate(v) if x == min(v)])
for key in dict.fromkeys([(12, 0), (12, 6), (32, 0), (32, 16),
                          min(keys, key=linear.get), max(keys, key=linear.get)]):
    print("linear", key, outer[key], linear[key])
closest = min(keys, key=linear.get)
print("minimum gap: (odd, even) =", *parity[closest])
print("first negative linear:", first_linear, "first negative of any degree:", first_any)
for key in dict.fromkeys(k for k in (first_linear, first_any[0] if first_any else None) if k is not None):
    print("certificate:", key, outer[key], mu, "C[0..d] =", chains[key])
```
