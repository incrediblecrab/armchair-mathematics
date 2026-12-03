```python
from itertools import combinations_with_replacement, permutations, product
import numpy as np

# Use k_i = 2*t_i < L_i in every fiber. Then D is even regardless of
# starts, the height test is modulo m, and W >= sum(k_i) = 2*m.
def test(m, L, height_tuples):
    caps = [(ell - 1) // 2 for ell in L]
    T = np.array([t for t in product(*(range(a + 1) for a in caps))
                  if sum(t) == m], dtype=np.int64)
    K = 2*T
    W = (K * (np.array(L) - K)).sum(axis=1)
    assert np.all(W >= 2*m)
    tested = missed = 0
    min_hits = len(T) + 1
    min_best_W = None
    first_miss = None
    for y in height_tuples:
        ok = (T @ y) % m == 0
        hits = int(ok.sum())
        tested += 1
        min_hits = min(min_hits, hits)
        if hits:
            best = int(W[ok].max())
            min_best_W = best if min_best_W is None else min(min_best_W, best)
        else:
            missed += 1
            if first_miss is None:
                first_miss = y
    print("m", m, "L", L, "height_tuples", tested, "uncovered", missed,
          "min_hits", min_hits, "min_best_W_among_covered", min_best_W,
          "first_miss", first_miss)

# Even k makes the lifts of heights from C_m to C_(2m) irrelevant.
# Include repeated short heights, even when no squarefree realization exists.
for m in (4, 6, 8, 10):
    for short in combinations_with_replacement(range(m//2, m), 3):
        if sum(short) == 2*m + 1:
            heights = ((0, h, *ys) for h in range(2, m, 2)
                       for ys in product(range(1, m, 2), repeat=3))
            test(m, (m, m, *short), heights)

# Smallest prime case: normalize the first two heights to 0,1 mod 5.
test(5, (4, 4, 4, 4, 5), ((0, 1, *ys) for ys in permutations((2, 3, 4))))
```
