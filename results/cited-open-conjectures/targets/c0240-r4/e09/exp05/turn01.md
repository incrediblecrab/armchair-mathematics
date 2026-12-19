```python
from collections import defaultdict
import numpy as np

n = 23
target = 1 << (n - 8)

def affine_key(B):
    # The lexicographically least affine image starts at zero.
    return min(tuple(sorted(d * (x - b) % n for x in B))
               for d in range(1, n) for b in B)

interval = affine_key(tuple(range(8)))
classes = defaultdict(list)
for p in range(1, 8):
    for gap in range(1, 15):  # the other gap has length 15-gap
        B = tuple(range(p)) + tuple(range(p + gap, 8 + gap))
        classes[affine_key(B)].append(B)
skipped = classes.pop(interval, [])
reps = sorted(min(shapes) for shapes in classes.values())
# Every labelled two-run set has exactly two choices of starting run.
labelled = sum(map(len, classes.values())) * n // 2
print("noninterval affine classes:", len(reps), "labelled two-run sets:", labelled,
      "labelled affine intervals skipped:", len(skipped) * n // 2, flush=True)

# extensions[u] counts all subsets of Z/23 containing the point mask u.
extensions = np.empty(1 << n, dtype=np.int32)
extensions[0] = 1 << n
for j in range(n):
    k = 1 << j
    extensions[k:2*k] = extensions[:k] >> 1

def translate_masks(B):
    return np.array([sum(1 << ((b + t) % n) for b in B) for t in range(n)],
                    dtype=np.int32)

for r in (7, 9, 11):
    shifts = []
    for h in range(1, n):
        for a in range(1, n):
            cycle = tuple((a + i*h) % n for i in range(r))
            if 0 not in cycle:
                shifts.append((0,) + cycle)
    T = np.array(shifts, dtype=np.int32)
    assert len(T) == (n - 1) * (n - r)
    width = 1 << (r + 1)
    profiles = np.arange(width, dtype=np.int32)
    x = profiles >> 1
    neighbor = (x >> 1) | ((x & 1) << (r - 1))
    cover = (x | neighbor) == (1 << r) - 1
    centered_edge = ((profiles & 1) != 0) & ((x & neighbor) != 0)
    accept = cover | centered_edge

    best, worst, wins, ties, best_count = -1, 1 << n, 0, 0, 0
    for B in reps:
        blocks = translate_masks(B)[T]
        unions = np.empty((len(T), width), dtype=np.int32)
        unions[:, 0] = 0
        for j in range(r + 1):
            k = 1 << j
            np.bitwise_or(unions[:, :k], blocks[:, j, None], out=unions[:, k:2*k])
        w = extensions[unions]
        for j in range(r + 1):
            k = 1 << j
            v = w.reshape(len(T), -1, 2*k)
            v[:, :, :k] -= v[:, :, k:]
        assert w.min() >= 0 and np.all(w.sum(axis=1) == 1 << n)
        assert np.all(w[:, 1::2].sum(axis=1) == target)
        sizes = w[:, accept].sum(axis=1, dtype=np.int64)
        wins += int(np.count_nonzero(sizes > target))
        ties += int(np.count_nonzero(sizes == target))
        worst = min(worst, int(sizes.min()))
        local = int(sizes.max())
        if local > best:
            best, best_count = local, 0
            i = int(sizes.argmax())
            best_B, best_T, best_w = B, shifts[i], w[i].copy()
        if local == best:
            best_count += int(np.count_nonzero(sizes == best))

    # Independently reconstruct every profile weight for the maximizing example
    # by testing translate containment directly on all 2^23 ground subsets.
    histogram = np.zeros(width, dtype=np.int64)
    blocks = translate_masks(best_B)[list(best_T)]
    for start in range(0, 1 << n, 1 << 17):
        S = np.arange(start, start + (1 << 17), dtype=np.int32)
        profile = np.zeros(len(S), dtype=np.uint16)
        for j, block in enumerate(blocks):
            profile |= ((S & block) == block).astype(np.uint16) << j
        histogram += np.bincount(profile, minlength=width)
    assert np.array_equal(histogram, best_w)
    parts = tuple(int(histogram[p].sum()) for p in
                  (centered_edge & ~cover, cover & ~centered_edge, cover & centered_edge))
    assert sum(parts) == best
    print(dict(r=r, representative_ordered_cases=len(reps)*len(T),
               labelled_ordered_cases=labelled*len(T), minimum=worst,
               maximum=best, deficit=target-best, above_target=wins, at_target=ties,
               maximizing_representative_cases=best_count, B=best_B, shifts=best_T,
               centered_only_cover_only_both=parts), flush=True)
    if best > target:
        print("positive accepted (profile mask, exact weight):",
              [(int(i), int(histogram[i])) for i in np.flatnonzero(accept & (histogram > 0))],
              flush=True)
```
