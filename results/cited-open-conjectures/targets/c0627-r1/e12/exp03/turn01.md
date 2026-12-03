```python
from collections import Counter
from itertools import product
from math import comb, prod
import numpy as np

for q, r, k in [(3, 1, 1), (2, 4, 4), (3, 4, 4), (3, 4, 5),
                (4, 4, 4), (5, 4, 4), (8, 4, 4), (9, 4, 4)]:
    m = k*q
    T = m + r*(q-1)
    zero = (0,)*r

    # dp[j, g] counts indexed j-subsets of the unmarked sequence summing to g.
    dp = np.zeros((m+1,) + (q,)*r, dtype=object)
    for j in range(m):
        dp[(j,) + zero] = comb(m-1, j)
    for i in range(r):
        for _ in range(q-1):
            dp[1:] = dp[1:] + np.roll(dp[:-1], 1, axis=i+1)

    unmarked = dp[(m,) + zero]
    assert dp[m].sum() == comb(T-1, m)
    assert dp[m-1].sum() == comb(T-1, m-1)
    hist = Counter()
    for v in product(range(q), repeat=r):
        a = tuple((-x) % q for x in v)
        count = unmarked + dp[(m-1,) + a]
        predicted = comb(m-1, sum(a)) * prod(comb(q-1, x) for x in a)
        assert count == predicted, (q, r, k, v, count, predicted)
        hist[count] += 1

    print(f"{q=} {r=} {k=} {T=}: unmarked={unmarked}, marks={q**r}, "
          f"avoiding_marks={hist[0]}, min={min(hist)}, "
          f"marks_at_min={hist[min(hist)]}, max={max(hist)}")
    if (q, r, k) == (3, 4, 4):
        print("Exact histogram (indexed count, number of marks):", sorted(hist.items()))
```
