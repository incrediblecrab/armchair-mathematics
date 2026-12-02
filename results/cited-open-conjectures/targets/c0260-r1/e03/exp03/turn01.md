```python
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import numpy as np

n = 17
print("Local graph-data candidates:",
      sorted({p.name for pat in ("*.g6", "*.s6", "*snark*", "*permutation*")
              for p in Path(".").glob(pat) if p.is_file()}))

# Work with every possible pair of cyclic orders, without assuming a catalogue
# permutation. By relabeling spoke colors, a proper ring word starts with 0,1.
hist = Counter()
reps = {}
batch = 32768
for start in range(0, 3**15, batch):
    q = np.arange(start, min(start + batch, 3**15), dtype=np.int32)
    w = np.empty((n, len(q)), dtype=np.uint8)
    w[0], w[1] = 0, 1
    for i in range(2, n):
        w[i] = (w[i-1] + 1 + q % 3) % 4
        q //= 3
    w = w[:, w[-1] != 0]
    b = np.left_shift(np.uint8(1), w)
    # Ring edge i conflicts with the spokes at i-1, i, i+1, i+2.
    avail = 15 ^ (np.roll(b, 1, axis=0) | b |
                  np.roll(b, -1, axis=0) | np.roll(b, -2, axis=0))
    t = np.count_nonzero(avail, axis=0)
    hist.update({i: int(v) for i, v in enumerate(np.bincount(t)) if v})
    for j in np.flatnonzero(t <= 8):
        word = w[:, j].tolist()
        masks = avail[:, j].tolist()
        order = sorted(range(4), key=lambda c: (word.count(c), masks.count(1 << c), c))
        sig = (int(t[j]), tuple((word.count(c), masks.count(1 << c)) for c in order))
        if sig not in reps:
            reps[sig] = tuple(order.index(c) for c in word)

assert sum(hist.values()) * 12 == 3**17 - 3
print("Number of eligible ring gaps -> proper words (first two colors fixed):",
      sorted(hist.items()))
print("Low-gap signatures:", len(reps))

# A pair of eligible gaps can fail only if both have the same singleton
# available color AND a spoke joins their endpoints. Each gap conflicts
# with at most four gaps across the rings. Thus singleton counts x,y can
# block at most min(x*y,4*x,4*y) pairs of that color.
groups = defaultdict(list)
for (t, sig), word in reps.items():
    groups[tuple(k for k, s in sig)].append((t, sig, word))

best = 290
example = None
for freq, group in groups.items():
    for a, A, u in sorted(group):
        for b, B, v in sorted(group):
            if a*b - 4*min(a,b) >= best:
                continue
            for p in permutations(range(4)):
                if any(freq[i] != freq[p[i]] for i in range(4)):
                    continue
                xys = [(A[i][1], B[p[i]][1]) for i in range(4)]
                lb = a*b - sum(min(x*y, 4*x, 4*y) for x,y in xys)
                if lb < best:
                    best = lb
                    example = (u, tuple(p.index(c) for c in v), xys)

print("Low-gap universal lower bound on successful ordered gap pairs:", best)
print("Bound if either ring has >=9 eligible gaps:", min(hist)*5)
print("Extremal summary representative:", example)
```
