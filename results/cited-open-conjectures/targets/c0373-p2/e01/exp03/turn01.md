```python
from math import factorial, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n - a, a):
            yield (a,) + tail

def hooks(shape):
    return prod(w - c + sum(v > c for v in shape[r + 1:])
                for r, w in enumerate(shape) for c in range(w))

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for h, z in enumerate(b):
            out[i + h] += x * z
    return out

# Store ordinary coefficients in y = n - 51, clearing one common denominator.
S = factorial(46)
row = {}
for j in range(24):
    D = 2 * j
    values = [0] * (D + 2)
    for mu in partitions(j, j):
        den = hooks(mu)
        roots = (*range(j - len(mu)),
                 *(j + w - i for i, w in enumerate(mu, 1)))
        for y in range(D + 2):
            f, rem = divmod(prod(51 + y - r for r in roots), den)
            assert rem == 0
            values[y] += f * f

    # Interpolate from D+1 points; reserve the last point as a check.
    diffs = values[:-1]
    falling = [1]
    coeff = [0] * (D + 1)
    for m in range(D + 1):
        weight = diffs[0] * (S // factorial(m))
        for i, c in enumerate(falling):
            coeff[i] += weight * c
        falling = multiply(falling, [-m, 1])
        diffs = [b - a for a, b in zip(diffs, diffs[1:])]
    assert coeff[-1] * factorial(j) == S
    assert sum(c * (D + 1)**i for i, c in enumerate(coeff)) == S * values[-1]
    row[j] = coeff

for t in range(1, 4):
    new = {}
    for d in range(t, 24 - t):
        square = multiply(row[d], row[d])
        cross = multiply(row[d - 1], row[d + 1])
        assert len(square) == len(cross) == (2 << t) * d + 1
        new[d] = [a - b for a, b in zip(square, cross)]
    row = new
    target = range(3, 21)
    negatives = [(d, i) for d in target for i, c in enumerate(row[d]) if c < 0]
    zeros = sum(c == 0 for d in target for c in row[d])
    total = sum(len(row[d]) for d in target)
    print(f"t={t}: polynomials=18, coefficients={total}, "
          f"positive={total-len(negatives)-zeros}, zero={zeros}, negative={len(negatives)}")
    if negatives:
        print("Defects needing another sign test:", sorted({d for d, i in negatives}))
    den = S ** (2**t)
    at51 = [divmod(row[d][0], den) for d in target]
    assert all(rem == 0 for _, rem in at51)
    value, d = min((v, d) for d, (v, _) in zip(target, at51))
    print(f"Minimum H(51) at this depth: d={d}, value={value}")
```
