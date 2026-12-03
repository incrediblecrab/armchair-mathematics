```python
from collections import Counter
import numpy as np

# Every odd weight mod 8 is a signed c_x, with c_x = 1 + 4*b_x.
# Flipping signs on J turns XOR-zero subsets into subsets of syndrome XOR(J)
# by symmetric difference, translating all their residues by -sum_{x in J} c_x.
# Adding a linear form to b translates each syndrome's residues uniformly,
# so normalize b to zero on the four standard basis vectors.
xs = list(range(1, 16))
free = [x for x in xs if x not in (1, 2, 4, 8)]
syndromes = np.arange(16)
sizes, minima = Counter(), Counter()
lo, hi = 2048, 0
witness = None

for mask in range(1 << len(free)):
    high = {x for i, x in enumerate(free) if mask >> i & 1}
    c = [1 + 4 * (x in high) for x in xs]
    d = np.zeros((16, 8), dtype=np.int32)
    d[0, 0] = 1
    for x, w in zip(xs, c):
        d += np.roll(d[syndromes ^ x], w, axis=1)
    assert np.all(d.sum(axis=1) == 2048)
    sizes.update(np.count_nonzero(d, axis=1).tolist())
    minima.update(d.min(axis=1).tolist())
    lo, hi = min(lo, int(d.min())), max(hi, int(d.max()))

    if witness is None and np.any((d > 0) & (np.roll(d, 4, axis=1) == 0)):
        for j in range(1 << 15):
            s = offset = 0
            for i, x in enumerate(xs):
                if j >> i & 1:
                    s ^= x
                    offset += c[i]
            if not d[s, (offset + 4) % 8]:
                w = [(-v if j >> i & 1 else v) % 8 for i, v in enumerate(c)]
                labels = [((v + 1) // 2) % 4 for v in w]
                witness = (labels, np.roll(d[s], -offset).tolist())
                break

print("normalized (b, syndrome) cases:", sum(sizes.values()))
print("residue support size : cases", sorted(sizes.items()))
print("smallest bin count : cases", sorted(minima.items()))
print("global bin-count extrema:", lo, hi)
print("n=4 candidate (labels in x=1..15 order, XOR-zero residue counts):", witness)
```
