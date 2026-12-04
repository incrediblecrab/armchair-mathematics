```python
from itertools import product, combinations
from collections import Counter
import numpy as np

def vectors(q, r):
    return np.array(list(product(range(q), repeat=r)), dtype=np.int16)

bits = vectors(2, 9).reshape(512, 3, 3)
bases = [
    np.array([[(v >> j) & 1 for v in cols] for j in range(3)], dtype=np.int16)
    for cols in combinations(range(1, 8), 3) if cols[0] ^ cols[1] != cols[2]
]
assert len(bases) == 28

def setup(q):
    Z = vectors(q, 3)
    p = Z.sum(axis=1, dtype=np.int16)
    b = p + q * (Z == 0).sum(axis=1, dtype=np.int16)
    radix = np.array([q*q, q, 1], dtype=np.int16)
    high = ((Z @ bits.transpose(0, 2, 1)) & 1) * (q // 2)
    return Z, p, b, radix, high

def lift_images(B, q, data):
    Z, p, b, radix, high = data
    return (((Z @ B.T + high) & (q-1)) @ radix)

def hits(Y, p, b, i):
    # Start with M(A). Remove a selection from M(A) at Mx and
    # add a selection one term longer from A at the same group element.
    if i == 0:
        forward = (p[Y] == b)
        reverse = (b[Y] == p)
    else:
        forward = (b[Y] == p + 1)
        reverse = (p[Y] + 1 == b)
    n = np.count_nonzero(forward, axis=1)
    # x -> -x interchanges the two directions, including at a binary offset.
    assert np.array_equal(n, np.count_nonzero(reverse, axis=1))
    return n

data4, data8 = setup(4), setup(8)
h4, h8, h1 = Counter(), Counter(), Counter()
surv4 = []
for B in bases:
    n = hits(lift_images(B, 4, data4), *data4[1:3], 0)
    h4.update(n.tolist())
    surv4.extend(B + 2 * bits[j] for j in np.flatnonzero(n == 0))

offsets = vectors(2, 3)
packed_offsets = (4 * offsets) @ data8[3]
surv8_by_base = Counter()
final_by_offset = Counter()
examples = []
for B in surv4:
    Y = lift_images(B, 8, data8)
    n = hits(Y, *data8[1:3], 0)
    h8.update(n.tolist())
    keep = np.flatnonzero(n == 0)
    surv8_by_base[len(keep)] += 1
    if not len(keep):
        continue
    for ci, offset in enumerate(packed_offsets):
        # Adding 4 in C8 toggles the high bit of the corresponding digit.
        n1 = hits(Y[keep] ^ offset, *data8[1:3], 1)
        h1.update(n1.tolist())
        holes = np.flatnonzero(n1 == 0)
        final_by_offset[ci] += len(holes)
        for t in holes[:max(0, 3-len(examples))]:
            examples.append(((B + 4*bits[keep[t]]).tolist(), offsets[ci].tolist()))

def summary(label, h):
    pos = [k for k in h if k]
    print(label, "tested", sum(h.values()), "survived", h[0],
          "min/max positive distinct oriented witnesses",
          (min(pos), max(pos)) if pos else None)

summary("mod 4, i=0, x=(0,8z)", h4)
summary("mod 8, i=0, x=(0,4z)", h8)
summary("mod 8, i=1, x=(1,4z)", h1)
assert sum(h8.values()) == 512*h4[0] and sum(h1.values()) == 8*h8[0]
print("mod-8 survivors per mod-4 survivor, histogram:", sorted(surv8_by_base.items()))
print("final survivors by offset (lexicographic):", [final_by_offset[j] for j in range(8)])
print("first remaining (B rows,c):", examples)
```
