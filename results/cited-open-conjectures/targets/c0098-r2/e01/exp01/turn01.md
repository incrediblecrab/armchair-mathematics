```python
from collections import Counter
from itertools import combinations
from math import comb, isqrt
from sympy import Matrix, expand, factorint, primerange, symbols

def axis(i, t):
    return tuple(t if k == i else 0 for k in range(3))

def direction(a, b, p):
    v = tuple((y - x) % p for x, y in zip(a, b))
    inv = pow(next(x for x in v if x), -1, p)
    return tuple(x * inv % p for x in v)

print("p |A| h directions gap r e")
for p in primerange(2, 201):
    if p % 3 != 1:
        continue
    h = (p - 1) // 3
    H = {pow(u, 3, p) for u in range(1, p)}
    A = [(0, 0, 0)] + [axis(i, t) for i in range(3) for t in sorted(H)]
    assert len(set(A)) == p and all(axis(i, 1) in A for i in range(3))

    actual = Counter(direction(a, b, p) for a, b in combinations(A, 2))
    expected = {axis(i, 1): comb(h + 1, 2) for i in range(3)}
    for i, j in combinations(range(3), 2):
        for t in H:
            v = [0, 0, 0]
            v[i], v[j] = 1, -t % p
            expected[tuple(v)] = h
    assert actual == expected

    # Every mixed monomial has zero coefficient: each point has support at most one.
    for r in range(1, p):
        coeff = tuple(sum(pow(a[i], r, p) for a in A) % p for i in range(3))
        if any(coeff):
            break
    d = len(actual)
    e = r + d - p - 1
    assert (d, r, coeff, e) == (p + 2, h, (h, h, h), h + 1)
    print(p, len(A), h, d, d - (p + 1), r, e)
    if p == 7:
        print("p=7 normalized directions and unordered-pair counts:", sorted(actual.items()))

# Factoring X_i out of row i in (7.18) leaves rows [s_i^3, 1, s_i]
# for s_i=X_i^h and U_i=X_i^(h+1). Check the residual identity exactly.
s = symbols("s0:3")
det = Matrix([[x**3, 1, x] for x in s]).det()
vandermonde = (s[1] - s[0]) * (s[2] - s[0]) * (s[2] - s[1])
assert expand(det - sum(s) * vandermonde) == 0
print("Symbolic determinant certificate: det = (s0+s1+s2) * Vandermonde")

# Certify the large cube subgroup by order, without materializing A or its pairs.
p = 2147483647
assert all(p % k for k in range(2, isqrt(p) + 1)) and p % 3 == 1
h = (p - 1) // 3
omega = pow(7, 3, p)
factors = factorint(h)
residues = {int(q): pow(omega, h // int(q), p) for q in factors}
assert pow(omega, h, p) == 1 and all(v != 1 for v in residues.values())
d = 3 + 3 * h
print("large p, cube generator, h, factors, order-test residues:",
      p, omega, h, factors, residues)
print("large |A|, directions, gap, r, e:", 1 + 3*h, d, d-p-1, h, h+d-p-1)
```
