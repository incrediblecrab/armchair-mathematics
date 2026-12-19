```python
from functools import cache
from itertools import combinations, product
from math import comb
import numpy as np

# A bit represents one exponent, in ascending lexicographic order.
@cache
def slice_ideals(d, n):
    if n == 0:
        return (0, 1)
    width = d ** (n - 1)
    smaller = slice_ideals(d, n - 1)
    chains = [(0, (1 << width) - 1)]
    for i in range(d):
        chains = [(bits | (s << (i * width)), s)
                  for bits, prev in chains for s in smaller if (s & prev) == s]
    return tuple(bits for bits, _ in chains)

def check(d, m):
    box = list(product(range(d), repeat=m))
    low = sorted((a for a in box if sum(a) <= d), reverse=True)
    N = comb(m + d, d)
    assert len(low) == N - m

    # Generate Omega' independently of the box and check the index shift.
    omega = sorted((a + (d - sum(a),)
                    for a in product(range(d + 1), repeat=m)
                    if sum(a) <= d and d not in a[1:]), reverse=True)
    assert omega[0] == (d,) + (0,) * m
    assert [a[:-1] for a in omega[1:]] == low

    # Exact maximum over ALL box order ideals, not just lex ideals.
    # State: last slice, exact number of retained low-degree exponents.
    tail = list(product(range(d), repeat=m - 1))
    masks = slice_ideals(d, m - 1)
    supers = [[j for j, t in enumerate(masks) if (s & t) == s] for s in masks]
    B = len(low)
    neg = -10**8
    dp = np.full((len(masks), B + 1), neg, dtype=np.int64)
    dp[masks.index((1 << len(tail)) - 1), 0] = 0
    for i in range(d):
        level = sum(1 << j for j, a in enumerate(tail) if i + sum(a) <= d)
        nxt = np.full_like(dp, neg)
        for j, s in enumerate(masks):
            c = (s & level).bit_count()
            best = dp[supers[j]].max(axis=0)[:B + 1 - c]
            nxt[j, c:] = np.where(best == neg, neg, best + s.bit_count())
        dp = nxt
    by_budget = np.maximum.accumulate(dp.max(axis=0))
    observed = [int(by_budget[N - r]) for r in range(m, N + 1)]
    predicted = [sum(a[i] * d**(m - 1 - i) for i in range(m)) for a in omega]
    assert observed == predicted, (d, m, observed, predicted)
    print(f"d={d} m={m}: all {len(observed)} bounds sharp; endpoints {observed[0]}, {observed[-1]}")

    if (d, m) == (3, 4):
        # Independent certificate: every choice of five omissions forces
        # at least the union of their five coordinatewise upper shadows.
        shadows = [sum(1 << j for j, b in enumerate(box)
                       if all(x <= y for x, y in zip(a, b))) for a in low]
        hist = {}
        for a, b, c, e, f in combinations(shadows, 5):
            n = (a | b | c | e | f).bit_count()
            hist[n] = hist.get(n, 0) + 1
        assert sum(hist.values()) == comb(B, 5)
        print("r=4..35 maxima:", observed)
        print("first five low exponents:", low[:5], "omega'_6:", omega[5])
        print("five-subsets:", sum(hist.values()), "minimum shadow:", min(hist),
              "minimizers:", hist[min(hist)], "largest complement:", len(box) - min(hist))
        lexkeep = [a for a in box if a < low[4]]
        print("lex equality ideal, retained counts by degree:",
              [sum(sum(a) == k for a in lexkeep) for k in range(9)])

for d, m in [(1, 4), (5, 1), (5, 2), (2, 5), (4, 3), (3, 4)]:
    check(d, m)
```
