```python
from collections import Counter
from itertools import combinations, product
from math import comb

p = 7
frame = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
space = list(product(range(p), repeat=3))
remaining = [x for x in space if x not in frame]

def normalize(v):
    inv = pow(next(t for t in v if t), -1, p)
    return tuple(t * inv % p for t in v)

norm = {v: normalize(v) for v in space if any(v)}
bits = {d: 1 << i for i, d in enumerate(sorted(set(norm.values())))}

def direction(a, b):
    return norm[tuple((y - x) % p for x, y in zip(a, b))]

def multiplicities(points):
    return Counter(direction(a, b) for a, b in combinations(points, 2))

frame_dirs = multiplicities(frame)
assert len(frame_dirs) == 6 and len(bits) == 57
base = sum(bits[d] for d in frame_dirs)

pts, spokes, masks = [], [], []
five_hist = Counter()
for x in remaining:
    ds = {direction(x, f) for f in frame}
    if len(ds) != 4:  # x lies on a frame edge
        continue
    s = sum(bits[d] for d in ds)
    pts.append(x)
    spokes.append(s)
    masks.append(base | s)
    five_hist[(base | s).bit_count()] += 1

n = len(pts)
edge = [[0] * n for _ in range(n)]
for i, j in combinations(range(n), 2):
    b = bits[direction(pts[i], pts[j])]
    if not (b & spokes[i]):  # no frame point lies on this secant
        edge[i][j] = b

cap_hist = Counter()
best = 22
witness = None
for i in range(n):
    for j in range(i + 1, n):
        ij = edge[i][j]
        if not ij:
            continue
        partial = masks[i] | masks[j] | ij
        for k in range(j + 1, n):
            ik, jk = edge[i][k], edge[j][k]
            if not ik or not jk or ij == ik:
                continue
            count = (partial | masks[k] | ik | jk).bit_count()
            cap_hist[count] += 1
            if count < best:
                best = count
                witness = frame + (pts[i], pts[j], pts[k])

total = comb(len(remaining), 3)
print("Frame determinant: 1")
print("Fifth points rejected for collinearity:", len(remaining) - n)
print("Five-point cap extensions by direction count:", dict(sorted(five_hist.items())))
print("Seven-point extensions covered:", total)
print("Noncaps:", total - sum(cap_hist.values()))
print("Seven-point caps by direction count:", dict(sorted(cap_hist.items())))
print("Caps with at most seven directions:", sum(v for d, v in cap_hist.items() if d <= 7))
if witness is not None:
    cert = multiplicities(witness)
    assert len(cert) == best and sum(cert.values()) == 21
    assert all(len({direction(a, b) for b in witness if b != a}) == 6 for a in witness)
    print("Minimum:", best, "witness:", witness)
    print("Normalized directions and pair multiplicities:", sorted(cert.items()))
```
