```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod

def certificate(p, radii):
    points = [(0, 0, 0)] + [
        tuple(r if j == i else 0 for j in range(3))
        for i, C in enumerate(radii) for r in C
    ]
    assert len(set(points)) == len(points) == p
    det = prod(min(C) for C in radii) % p  # Origin and one point on each axis
    assert det != 0
    directions = Counter()
    for x, y in combinations(points, 2):
        v = tuple((b - a) % p for a, b in zip(x, y))
        inv = pow(next(t for t in v if t), -1, p)
        directions[tuple(t * inv % p for t in v)] += 1
    return det, directions

def exhaustive(p):
    # Independent axis scalings and axis permutations preserve direction counts.
    reps = {}
    for s in range(1, p - 2):
        reps[s] = sorted({
            min(tuple(sorted(k*x % p for x in C)) for k in range(1, p))
            for C in combinations(range(1, p), s)
        })

    @cache
    def quotient_size(X, Y):
        return len({y * pow(x, -1, p) % p for x in X for y in Y})

    best, witness, classes, minimizers = p*p + p + 2, None, 0, 0
    for a, b, c in combinations_with_replacement(reps, 3):
        if a + b + c != p - 1:
            continue
        for X, Y, Z in product(reps[a], reps[b], reps[c]):
            if (a == b and X > Y) or (b == c and Y > Z):
                continue
            classes += 1
            d = 3 + quotient_size(X, Y) + quotient_size(X, Z) + quotient_size(Y, Z)
            assert d >= p + 2 + c - a
            if d < best:
                best, witness, minimizers = d, (X, Y, Z), 0
            minimizers += (d == best)
    det, directions = certificate(p, witness)
    assert len(directions) == best
    print(f"{p=}, {classes=}, minimum={best}, {minimizers=}, {witness=}, {det=}")

for p in (5, 7, 11, 13):
    exhaustive(p)

for p in range(7, 101, 3):
    if any(p % k == 0 for k in range(2, isqrt(p) + 1)):
        continue
    H = tuple(x for x in range(1, p) if pow(x, (p - 1)//3, p) == 1)
    det, directions = certificate(p, (H, H, H))
    assert len(directions) == p + 2
    print(f"subgroup: p={p}, |H|={len(H)}, determinant={det}, directions={len(directions)}")
    if p == 7:
        print("p=7 normalized direction : unordered-pair multiplicity", sorted(directions.items()))
```
