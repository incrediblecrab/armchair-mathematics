```python
from collections import Counter, defaultdict
from itertools import product
import numpy as np

L = {0, 1, 3}
G = (1 << 21) - 1
blocks = []
placements = defaultdict(int)
for j, s in product(range(3), range(7)):
    rows = [0, 0, 0]
    rows[j] = 127
    rows[(j + 1) % 3] = sum(1 << ((s + x) % 7) for x in L)
    rows[(j + 2) % 3] = sum(1 << ((s - x) % 7) for x in L)
    b = sum(r << (7 * i) for i, r in enumerate(rows))
    bit = 1 << len(blocks)
    blocks.append(b)
    h = b
    while True:
        placements[h] |= bit
        if not h:
            break
        h = (h - 1) & b

# Bits 7*j through 7*j+6 are exactly M_j(H).
W = Counter(placements.values())
assert len(set(blocks)) == 21 and all(b.bit_count() == 13 for b in blocks)
assert sum(m.bit_count() * w for m, w in W.items()) == 21 * 8192
assert all(sum(w for m, w in W.items() if m & (1 << i)) == 8192
           for i in range(21))
print("distinct eligible holes, distinct mask triples:", len(placements), len(W))

# Anchor at any member of a clique having the minimum placement count k.
# Every member must meet the anchor mask and have at least k placements.
masks = np.array(list(W), dtype=np.int64)
weights = np.array([W[int(m)] for m in masks], dtype=np.int64)
sizes = np.array([int(m).bit_count() for m in masks])
print("k | masks of size k | holes of size-k mask | largest anchor bound")
bounds = []
for k in sorted(set(sizes.tolist())):
    a = masks[sizes == k]
    p, w = masks[sizes >= k], weights[sizes >= k]
    bound = max(int(w[(p & m) != 0].sum()) for m in a)
    bounds.append(bound)
    print(k, len(a), int(weights[sizes == k].sum()), bound)
print("unrestricted upper bound from minimum-placement anchors:", max(bounds))

# Seek a short independent upper certificate. Each row uses a seven-cycle
# of columns in F_8 x F_8 x F_2^2, encoded as eight binary coordinates.
power = [1]
for _ in range(6):
    z = power[-1] << 1
    power.append(z ^ 11 if z & 8 else z)
assert sorted(power) == list(range(1, 8))

def rank(columns):
    pivots = [0] * 8
    for v in columns:
        while v:
            i = v.bit_length() - 1
            if not pivots[i]:
                pivots[i] = v
                break
            v ^= pivots[i]
    return sum(bool(v) for v in pivots)

B_indices = [[i for i in range(21) if (G ^ b) >> i & 1] for b in blocks]
for a, b, c, d in product(range(7), repeat=4):
    shifts = [(0, 0), (a, b), (c, d)]
    cols = [power[(x + u) % 7] | (power[(-x + v) % 7] << 3) | ((j + 1) << 6)
            for j, (u, v) in enumerate(shifts) for x in range(7)]
    if not all(rank(cols[i] for i in B_indices[t]) == 8 for t in (0, 7, 14)):
        continue
    ranks = [rank(cols[i] for i in ix) for ix in B_indices]
    assert ranks == [8] * 21
    print("dual XOR certificate: row shifts", shifts, "columns", cols)
    print("ranks on all B translates:", ranks)
    break
else:
    print("No certificate in the tested seven-cycle column form.")
```
