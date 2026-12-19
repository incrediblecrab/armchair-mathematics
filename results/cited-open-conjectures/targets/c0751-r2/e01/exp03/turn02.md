```python
from itertools import combinations
import numpy as np

for p, g in [(37, 10), (43, 6), (61, 13)]:
    O = [(0,)] + sorted({tuple(sorted({i, i*g % p, i*g*g % p}))
                         for i in range(1, p)})
    owner = {i: a for a, orbit in enumerate(O) for i in orbit}
    # One direct pair count per sum orbit suffices: multiplication by g
    # bijects the unordered representations of s with those of g*s.
    pairs = [[(owner[i], owner[(s-i) % p]) for i in range(p)
              if i < (s-i) % p] for s in (orbit[0] for orbit in O)]
    hist = np.zeros(p+1, dtype=np.int64)
    hist_floor = hist.copy()
    best, witness = p+1, None
    for start in range(0, 1 << len(O), 32768):
        masks = np.arange(start, min(start+32768, 1 << len(O)), dtype=np.uint32)
        B = np.array([(masks >> j) & 1 for j in range(len(O))], dtype=np.uint8)
        n = B[0] + 3*B[1:].sum(axis=0, dtype=np.uint8)
        eligible = (n >= 12) & (n % 4 == 0)
        masks, B, n = masks[eligible], B[:, eligible], n[eligible]
        odd = np.zeros(len(n), dtype=np.uint8)
        max_c = odd.copy()
        for orbit, terms in zip(O, pairs):
            c = np.zeros(len(n), dtype=np.uint8)
            for a, b in terms:
                c += B[a] & B[b]
            odd += len(orbit)*(c % 2)
            np.maximum(max_c, c, out=max_c)
        floor = n-max_c >= 8
        hist += np.bincount(odd, minlength=p+1)
        hist_floor += np.bincount(odd[floor], minlength=p+1)
        if np.any(floor) and int(odd[floor].min()) < best:
            best = int(odd[floor].min())
            witness = int(masks[np.flatnonzero(floor & (odd == best))[0]])
    I = sorted(i for j, orbit in enumerate(O) if witness >> j & 1 for i in orbit)
    c = [0]*p
    for i, j in combinations(I, 2):
        c[(i+j) % p] += 1
    odd_counts = {s: len(I)-cs for s, cs in enumerate(c) if cs % 2}
    assert len(odd_counts) == best and len(I)-max(c) >= 8
    print("p, eligible, floor-pass, all-even among eligible, all-even with floor:",
          p, int(hist.sum()), int(hist_floor.sum()), int(hist[0]), int(hist_floor[0]))
    print("with floor: minimum number of odd chord classes, masks attaining it:",
          best, int(hist_floor[best]))
    print("example attaining minimum: orbit seeds",
          [orbit[0] for j, orbit in enumerate(O) if witness >> j & 1],
          "size", len(I), "odd sum classes s -> m:", odd_counts, flush=True)
```
