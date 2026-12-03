```python
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial
import numpy as np

def expand(part, a, b):
    end = list(accumulate((1, 1, a, 1, b, 1, 1), initial=0))
    return tuple(end[i + length] - r
                 for i, length in enumerate(part)
                 for r in range(end[i], end[i + 1]))

def mask(part):
    return sum(1 << (p - 1) for p in part)

def chain_vector(lam, mu, masks, pop):
    w, lo, hi = lam[0], mask(mu), mask(lam)
    valid = np.ones(len(masks), dtype=bool)
    # Diagram containment is containment of column heights in ordinary D_lambda.
    for p in range(w):
        heights = pop[masks >> p]
        valid &= ((lo >> p).bit_count() <= heights) & (heights <= (hi >> p).bit_count())
    states = masks[valid]
    ix = np.full(len(masks), -1, dtype=np.intp)
    ids = np.arange(len(states), dtype=np.intp)
    ix[states] = ids
    assert ix[lo] >= 0 and ix[hi] >= 0

    edges = {}
    for p in range(w):
        # Extend a part p to p+1, or append a new row when p=0.
        bit = 1 << p
        can = (states & bit) == 0
        if p:
            can &= (states & (bit >> 1)) != 0
        src = ids[can]
        dst = ix[states[src] + bit - (bit >> 1)]
        keep = dst >= 0
        src, dst = src[keep], dst[keep]
        rows = pop[states[src] >> p]
        for r in np.unique(rows):
            same = rows == r
            edges[int(r), int(r) + p] = src[same], dst[same]

    sweep = [edges[cell] for cell in sorted(edges)]
    n = sum(lam) - sum(mu)
    assert len(sweep) == n
    v = np.zeros(len(states), dtype=object)
    v[ix[lo]] = 1
    c = [0]
    for k in range(1, n + 1):
        z = v.copy()
        for src, dst in sweep:
            z[dst] += z[src]
        v = z - v
        c.append(int(v[ix[hi]]))
    assert c[1] == 1 and c[2] == len(states) - 2 and c[-1] > 0
    return tuple(c), len(states)

def power_numerators(c):
    n = len(c) - 1
    den = factorial(n)
    out = [0] * (n + 1)
    falling = [1]
    for k in range(1, n + 1):
        falling = [x - (k - 1) * y for x, y in zip([0] + falling, falling + [0])]
        scale = c[k] * (den // factorial(k))
        for j, s in enumerate(falling):
            out[j] += scale * s
    return out, den

for u in (8, 9, 10, 11):
    w = u + 5
    masks = np.arange(1 << w, dtype=np.intp)
    pop = np.fromiter((m.bit_count() for m in range(1 << w)), dtype=np.int8)
    results = {}
    for a in range(1, u):
        b = u - a
        lam = expand((7, 6, 4, 3, 1), a, b)
        mu = expand((5, 2), a, b)
        n = sum(lam) - sum(mu)
        assert lam[0] == w and n == comb(u + 2, 2) + u + 6
        assert all(x > y for part in (lam, mu) for x, y in zip(part, part[1:]))
        c, ideals = chain_vector(lam, mu, masks, pop)
        coeff, den = power_numerators(c)
        linear = Fraction(coeff[1], den)
        assert linear == sum(Fraction((-1)**(k-1) * c[k], k) for k in range(1, n+1))
        assert coeff[0] == 0 and sum(coeff) == den
        assert sum(x << j for j, x in enumerate(coeff)) == den * ideals
        neg = [j for j in range(1, n+1) if coeff[j] < 0]
        zeros = [j for j in range(1, n+1) if coeff[j] == 0]
        results[a] = (c, linear, ideals, len(zeros), len(neg))
        if neg and a <= b:
            print("CANDIDATE", a, b, "lambda", lam, "mu", mu,
                  "negative coefficients", [(j, str(Fraction(coeff[j], den))) for j in neg],
                  "chain vector c[1:]", c[1:], flush=True)

    for a in results:
        assert results[a] == results[u-a], ("reflection mismatch", a, u-a)
    print(f"u={u}, width={w}, cells={n}; all {u-1} ordered splits checked, reflected chain vectors equal")
    print("a b | ideals | linear coefficient | zero,negative counts in degrees 1..n")
    for a in range(u//2, 0, -1):
        _, linear, ideals, z, neg = results[a]
        print(a, u-a, "|", ideals, "|", linear, "|", z, neg)
    amin = min(range(1, u//2+1), key=lambda a: results[a][1])
    print("minimum at", (amin, u-amin), "lambda", expand((7,6,4,3,1), amin, u-amin),
          "mu", expand((5,2), amin, u-amin), flush=True)
```
