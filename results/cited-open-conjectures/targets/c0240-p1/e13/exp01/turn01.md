```python
from collections import Counter
from itertools import combinations
from math import comb

for n, target in [(17, (6,) + (7,) * 7), (19, (3, 3) + (7,) * 7)]:
    full = (1 << n) - 1
    checked = 0
    capped_hist = Counter()
    survivors = set()

    for D in combinations(range(n), 11):
        mask = sum(1 << x for x in D)
        overlaps = []
        for s in range(1, (n + 1) // 2):
            shifted = ((mask << s) & full) | (mask >> (n - s))
            overlaps.append((mask & shifted).bit_count())
        assert sum(overlaps) == comb(11, 2)
        checked += 1
        if max(overlaps) <= 7:
            capped_hist[overlaps.count(7)] += 1
            if tuple(sorted(overlaps)) == target:
                survivors.add(D)

    assert checked == comb(n, 11)
    remaining = survivors.copy()
    reps = []
    while remaining:
        D = min(remaining)
        orbit = {
            tuple(sorted((a * x + b) % n for x in D))
            for a in range(1, n) for b in range(n)
        }
        assert orbit <= survivors
        reps.append(D)
        remaining -= orbit

    print(f"n={n}: checked={checked}, target={target}, "
          f"labelled survivors={len(survivors)}, affine classes={len(reps)}")
    print("Among blocks with all nonzero overlaps <= 7, "
          "number of inverse pairs at 7 -> labelled blocks:", dict(sorted(capped_hist.items())))
    print("Surviving affine representatives:", reps)
```
