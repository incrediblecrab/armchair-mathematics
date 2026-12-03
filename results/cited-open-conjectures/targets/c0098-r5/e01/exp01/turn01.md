```python
from itertools import combinations
from sympy import primerange

basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
rows = []
for p in primerange(2, 501):
    p = int(p)
    if p % 3 != 1:
        continue
    k = (p - 1) // 3
    H = [h for h in range(1, p) if pow(h, k, p) == 1]
    A = [(0, 0, 0)] + [tuple(h*x for x in v) for v in basis for h in H]
    assert len(set(A)) == p and set(basis) <= set(A)  # affine determinant 1

    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    directions = set()
    for a, b in combinations(A, 2):
        x, y, z = ((t-s) % p for s, t in zip(a, b))
        u = inv[x or y or z]
        directions.add((x*u % p, y*u % p, z*u % p))

    predicted = set(basis)
    for i, j in combinations(range(3), 2):
        for h in H:
            v = list(basis[i])
            v[j] = -h % p
            predicted.add(tuple(v))
    assert directions == predicted, (p, directions ^ predicted)

    # Every point has at most one nonzero coordinate, so these are all
    # possible coefficients of the positive-degree moment polynomial.
    for r in range(1, p):
        coeff = tuple(sum(pow(a[i], r, p) for a in A) % p for i in range(3))
        if any(coeff):
            break
    D = len(directions)
    e = r + D - p - 1
    assert (D, r, coeff, e) == (p+2, k, (k, k, k), k+1)
    rows.append((p, k, D, D-(p+1), r, e))
    if p == 7:
        print("p=7 certificate: H =", H, "A =", A)
        print("directions =", sorted(directions), "first moment coefficients =", coeff)

print("(p, k, D, gap above p+1, r, e):")
for row in rows:
    print(*row)
print("Eligible primes tested:", len(rows))
```
