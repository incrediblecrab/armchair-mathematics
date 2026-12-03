```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, t = ring("t", ZZ)

@cache
def gaussian(n, j):
    if j < 0 or j > n:
        return R.zero
    if j == 0 or j == n:
        return R.one
    return gaussian(n-1, j-1) + t**j * gaussian(n-1, j)

@cache
def tfact(n):
    if n == 0:
        return R.one
    return tfact(n-1) * sum((t**i for i in range(n)), R.zero)

def binary_weights(rows):
    # French diagram: r=0 is the bottom (longest) row.
    cells = [(r, c) for r, width in enumerate(rows) for c in range(width)]
    idx = {x: i for i, x in enumerate(cells)}
    n = len(cells)
    m = sum(r*width for r, width in enumerate(rows))
    attack, below, arm, leg1 = [], [], [], []
    for r, c in cells:
        attack.append(sum(1 << i for i, (s, d) in enumerate(cells)
                          if (s == r and d > c) or (s == r-1 and d < c)))
        below.append((1 << idx[r-1, c]) if r else 0)
        arm.append(rows[r]-1-c)
        leg1.append(sum(width > c for width in rows[r:]))
    weights = []
    for j in range(5):
        histogram = Counter()
        for S in combinations(range(n), j):
            mask = sum(1 << i for i in S)
            inv = sum((attack[i] & ~mask).bit_count() for i in S)
            desc = [i for i in S if below[i] and not (below[i] & mask)]
            inv -= sum(arm[i] for i in desc)
            maj = sum(leg1[i] for i in desc)
            assert inv >= 0 and maj <= m
            histogram[inv, m-maj] += 1
        assert histogram.total() == comb(n, j)
        weights.append(histogram)
    assert weights[0] == Counter({(0, m): 1})
    # Independent first-order check from the principal specialization in §2.6.
    assert weights[1] == Counter((c, m-r) for r, c in cells)
    return weights

for h in (2, 3, 4):
    lam = (4,)*h + (3, 3, 2) + (1,)*h
    rows = tuple(sum(x >= c for x in lam) for c in range(1, 5))
    n, m = sum(rows), sum(r*w for r, w in enumerate(rows))
    assert (n, m) == (5*h+8, 6*h+7)
    weights = binary_weights(rows)
    for k in (2, 3):
        G = []
        for histogram in weights:
            counts = Counter()
            for (inv, qexp), multiplicity in histogram.items():
                counts[(inv+k*qexp,)] += multiplicity
            G.append(R.from_dict(dict(counts)))

        X = []
        for a in range(5):
            # X[a] is the unnormalized J-to-P coefficient divided by b_mu.
            x = G[a] - sum((gaussian(n-2*i, a-i)*X[i] for i in range(a)), R.zero)
            X.append(x)

            # Check the extraction independently using the explicit inverse (7.2).
            direct = R.zero
            for j in range(a+1):
                d = a-j
                f = ((1-t**(n-2*j))*gaussian(n-a-j, d)).exquo(1-t**(n-a-j))
                direct += (-1)**d * t**comb(d, 2) * f * G[j]
            assert x == direct

            # b_mu/(1-t)^n = [a]_t! [n-2a]_t! / (1-t)^a.
            reduced, rem = x.div((1-t)**a)
            if rem:
                print("NONPOLYNOMIAL", h, k, a, "remainder", rem)
                continue
            C = reduced * tfact(a) * tfact(n-2*a)
            if a == 0:
                assert C == t**(k*m) * tfact(n)
                print("CONTROL", (h,k), "shift", k*m, "times t-factorial", n)
            if a < 2:
                continue
            coeff = {e[0]: int(v) for e, v in C.items()}
            if not coeff:
                print("ZERO", (h,k,a))
                continue
            lo, hi = min(coeff), max(coeff)
            neg = [(e, coeff[e]) for e in sorted(coeff) if coeff[e] < 0]
            print("TARGET", (h,k,a), "support", (lo,hi),
                  "gaps", hi-lo+1-len(coeff), "endpoints", (coeff[lo],coeff[hi]),
                  "min_on_support", min(coeff.values()), "negative_count", len(neg),
                  "first_negative", neg[:1],
                  "negative_count_before_t_factorials", sum(v < 0 for v in reduced.values()))
```
