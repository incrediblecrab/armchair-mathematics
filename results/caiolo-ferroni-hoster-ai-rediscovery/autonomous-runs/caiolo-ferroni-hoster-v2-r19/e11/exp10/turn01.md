```python
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
import numpy as np

def test(p, k):
    @lru_cache(None)
    def charts(n, d):
        # One RREF basis per direction; one offset per coset, zero on pivots.
        out = []
        for piv in combinations(range(n), d):
            free = [j for j in range(n) if j not in piv]
            offsets = np.zeros((p**len(free), n), dtype=np.int32)
            weights = np.zeros(n, dtype=np.int32)
            for i, j in enumerate(free):
                weights[j] = p**(len(free)-1-i)
                offsets[:, j] = np.arange(len(offsets)) // weights[j] % p
            slots = [(i, j) for i in range(d) for j in free if j > piv[i]]
            for entries in product(range(p), repeat=len(slots)):
                V = np.zeros((d, n), dtype=np.int32)
                for i, j in enumerate(piv):
                    V[i, j] = 1
                for (i, j), a in zip(slots, entries):
                    V[i, j] = a
                out.append((V, offsets, weights))
        return out

    xs = (0, 1, -1)
    Q = np.array([[(-1)**j * sum(x**i for i in range(j+1)) for x in xs]
                  for j in range(6)], dtype=np.int64)
    R = np.array([[(-x)**j for x in xs] for j in range(6)], dtype=np.int64)

    # F = Q^{-1}, H* = F R in the incidence algebra (Props. 4.6-4.7).
    # Store only the bottom row of F, setting entries for nonflats to zero.
    levels = [{} for _ in range(5)]
    counts = []
    for d in range(5):
        count = 0
        for V, base, weights in charts(4, d):
            f = np.tile(-Q[d+1], (len(base), 1))  # empty flat contribution
            if d == 4:
                h = R[5].copy()
            if d == 0:
                live = (base[:, :2] < k).all(axis=1) | (base[:, 2:] < k).all(axis=1)
            for s in range(d):
                total = np.zeros((len(base), 4), dtype=np.int64)
                for U, inner_offsets, _ in charts(d, s):
                    # U V is already RREF, with pivots among those of V.
                    child = (U @ V) % p
                    vals, child_weights = levels[s][child.tobytes()]
                    shifts = (inner_offsets @ V) % p
                    reps = (base[:, None, :] + shifts[None, :, :]) % p
                    ids = reps @ child_weights
                    total += vals[ids].sum(axis=1)
                f -= total[:, 1:] * Q[d-s]
                if d == 4:
                    h += total[0, 1:] * R[d-s]
                if s == d-1:
                    # Two distinct spanned affine hyperplanes span their parent.
                    live = total[:, 0] >= 2
            vals = np.empty((len(base), 4), dtype=np.int64)
            vals[:, 0] = live
            vals[:, 1:] = f * live[:, None]
            levels[d][V.tobytes()] = vals, weights
            count += int(live.sum())
            if d == 4:
                assert len(base) == 1 and live[0]
                h += f[0]
        counts.append(count)

    A, H1, C = map(int, h)
    B, rem = divmod(H1 - 16*A - C, 4)
    assert rem == 0 and counts[0] == 2*k*k*p*p-k**4
    disc = B*B - 4*A*C
    if (p, k) == (2, 1):
        assert (A, B, C, disc) == (9, 136, 79, 15652)
    print("p,k,A,B,C,disc:", (p, k, A, B, C, disc),
          "flat counts (ranks 1-5):", counts, "H*(0,1,-1):", tuple(map(int, h)),
          "4AC/B^2:", Fraction(4*A*C, B*B), flush=True)

for seed in ((2, 1), (5, 3), (7, 4)):
    test(*seed)
```
