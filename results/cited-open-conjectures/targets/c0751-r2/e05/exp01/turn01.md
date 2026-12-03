```python
from collections import Counter
from itertools import combinations
from math import gcd
import numpy as np

def secant_normals(points):
    out = set()
    for (x, y), (a, b) in combinations(points, 2):
        u, v = b - y, x - a
        g = gcd(u, v)
        u, v = u // g, v // g
        out.add((-u, -v) if u < 0 or (u == 0 and v < 0) else (u, v))
    return out

def level_masks(points, u, v):
    levels = {}
    for i, (x, y) in enumerate(points):
        t = u*x + v*y
        levels[t] = levels.get(t, 0) | (1 << i)
    return list(levels.values())

def canonical(points, W, H):
    images = []
    for swap in range(1 + (W == H)):
        p = [(y, x) if swap else (x, y) for x, y in points]
        for rx in (False, True):
            for ry in (False, True):
                images.append(sum(1 << ((W-1-x if rx else x) +
                                        W*(H-1-y if ry else y)) for x, y in p))
    return min(images)

pc = np.array([i.bit_count() for i in range(1 << 16)], dtype=np.uint8)

for W, H in [(4, 4), (4, 5), (5, 5)]:
    after_axes = 0
    by_size = Counter()
    reps = set()
    # The two coordinate normals require even numbers of occupied rows and
    # columns. Enumerating their exact supports leaves at most 16 sites.
    for nx in range(2, W+1, 2):
        for ny in range(2, H+1, 2):
            for xs in combinations(range(W), nx):
                for ys in combinations(range(H), ny):
                    P = [(x, y) for y in ys for x in xs]
                    masks = np.arange(1, 1 << len(P), dtype=np.uint32)
                    masks = masks[(pc[masks] & 1) == 0]
                    for line in level_masks(P, 1, 0) + level_masks(P, 0, 1):
                        masks = masks[(masks & line) != 0]
                    after_axes += len(masks)
                    cuts = [level_masks(P, u, v) for u, v in
                            secant_normals(P) - {(1, 0), (0, 1)}]
                    for lines in sorted(cuts, key=len, reverse=True):
                        if not len(masks):
                            break
                        odd = np.zeros(len(masks), dtype=bool)
                        for line in lines:
                            odd ^= (masks & line) != 0
                        masks = masks[~odd]
                    for mask in map(int, masks):
                        S = [p for i, p in enumerate(P) if mask >> i & 1]
                        assert all(len({u*x + v*y for x, y in S}) % 2 == 0
                                   for u, v in secant_normals(S))
                        by_size[len(S)] += 1
                        reps.add(canonical(S, W, H))
    print(f"{W}x{H}: nonempty even masks={(1 << (W*H-1))-1}, "
          f"after coordinate normals={after_axes}, planar all-even={sum(by_size.values())}, "
          f"by size={dict(sorted(by_size.items()))}, symmetry orbits={len(reps)}")
    print("orbit representatives (bit x+W*y):", [hex(r) for r in sorted(reps)])
```
