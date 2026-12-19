```python
from itertools import combinations
from collections import Counter
import numpy as np

# Translate the ninth heavy point to 0. The other eight are distinct
# nonzero points in F_2^4. Elementary transvections generate GL(4,2).
moves = [[x ^ (((x >> i) & 1) << j) for x in range(16)]
         for i in range(4) for j in range(4) if i != j]
def image(s, p):
    return sum(1 << p[x] for x in range(1, 16) if s >> x & 1)

remaining = {sum(1 << x for x in s) for s in combinations(range(1, 16), 8)}
orbits = []
while remaining:
    s = min(remaining)
    remaining.remove(s)
    stack, size = [s], 1
    while stack:
        t = stack.pop()
        for p in moves:
            v = image(t, p)
            if v in remaining:
                remaining.remove(v)
                stack.append(v)
                size += 1
    orbits.append(([x for x in range(1, 16) if s >> x & 1], size))

# First screen: use no light terms and use counts c=2u in the scale-8
# problem. Every one-drop template permits precisely these upper bounds
# on the nine u's: (3,3,3,3,3,3,3,3,2).
def screen(points):
    P = points + [0]
    span, basis = {0}, []
    for i, p in enumerate(points):
        if p not in span:
            basis.append(i)
            span |= {a ^ p for a in list(span)}
    assert len(basis) == 4
    free = [i for i in range(8) if i not in basis]
    # By an affine map over Z/4, set the upper bits to zero at 0 and
    # the four basis points. The other four upper-bit vectors are free.
    sums = [0] * 512
    for m in range(1, 512):
        b = m & -m
        sums[m] = sums[m ^ b] ^ P[b.bit_length() - 1]
    requirements = []
    for x in range(512):
        w = x.bit_count()
        if w % 2 or sums[x]:
            continue
        carry = sum(((sum((P[i] >> j) & 1 for i in range(9)
                          if x >> i & 1) // 2) & 1) << j for j in range(4))
        key = sum(((x >> i) & 1) << k for k, i in enumerate(free))
        good = np.zeros(32, dtype=bool)
        for z in range(512):
            if x & z & 256:
                continue
            if w + 2*z.bit_count() in (4, 20):
                good[carry ^ sums[z]] = True
        if good.any():
            requirements.append((key, good))
    lifts = np.arange(1 << 20, dtype=np.uint32)
    digits = [(lifts >> (5*k)) & 31 for k in range(4)]
    live = np.ones(len(lifts), dtype=bool)
    for key, good in requirements:
        a = np.zeros(len(lifts), dtype=np.uint8)
        for k in range(4):
            if key >> k & 1:
                a ^= digits[k].astype(np.uint8)
        live &= ~good[a]
    return int(live.sum()), Counter(int(g.sum()) for _, g in requirements)

print("heavy parity orbits:", len(orbits), "total placements:", sum(n for _, n in orbits))
for pts, n in orbits:
    survivors, cover = screen(pts)
    print("heavy8", pts, "orbit", n, "even-screen survivors / 1048576:",
          survivors, "mask syndrome sizes:", sorted(cover.items()))
```
