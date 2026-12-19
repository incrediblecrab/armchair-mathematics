```python
import itertools as it
import math
import os
import tempfile
from collections import Counter
import numpy as np

# Index each row by (height mod 2, height mod 5). Since 21 is odd,
# normalize the larger parity class to be even. The remaining height
# relabelings are precisely the 20 affine permutations of C5.
T = math.comb(21, 10)
perms = np.array([[(a*j+b) % 5 for j in range(5)]
                  for a in range(1, 5) for b in range(5)], dtype=int)
weights = np.array([11**j for j in reversed(range(5))])
neg = [0, 4, 3, 2, 1]
rows = [[] for _ in range(22)]
for h in it.product(range(11), repeat=5):
    if sum(h) <= 21:
        rows[sum(h)].append(h)
index = [{h: i for i, h in enumerate(level)} for level in rows]
H = [np.array(level, dtype=np.int16) for level in rows]
keys = [h[:, perms] @ weights for h in H]
F = []
for m, level in enumerate(rows):
    # F[m][i,k,r] counts k-subsets with sum r mod 5, with distinct
    # positions even when several points project to the same height.
    f = np.zeros((len(level), 11, 5), dtype=np.int32)
    if m == 0:
        f[0, 0, 0] = 1
    else:
        dst = [[] for _ in range(5)]
        src = [[] for _ in range(5)]
        for i, h in enumerate(level):
            j = next(j for j, v in enumerate(h) if v)
            p = list(h)
            p[j] -= 1
            dst[j].append(i)
            src[j].append(index[m-1][tuple(p)])
        for j in range(5):
            if dst[j]:
                prev = F[-1][src[j]]
                f[dst[j]] = prev
                f[dst[j], 1:] += np.roll(prev[:, :-1], j, axis=2)
    assert np.all(f.sum(axis=2) == [math.comb(m, k) for k in range(11)])
    F.append(f)

profiles, counts, orbit_sizes = [], [], []
for e in range(11, 22):
    o = 21-e
    p2 = sum(math.comb(o, k)*math.comb(e, 10-k) for k in range(0, 11, 2))
    for i in np.flatnonzero(keys[e][:, 0] == keys[e].max(axis=1)):
        stabilizer = np.flatnonzero(keys[e][i] == keys[e][i, 0])
        qkeys = keys[o][:, stabilizer]
        ix = np.flatnonzero(keys[o][:, 0] == qkeys.max(axis=1))
        joint_stab = (qkeys[ix] == keys[o][ix, :1]).sum(axis=1)
        orbit_sizes.append(40 // joint_stab)
        profiles.append(np.column_stack((np.broadcast_to(H[e][i], (len(ix), 5)),
                                         H[o][ix])))
        by_k = (F[o][ix] * F[e][i, ::-1][:, neg]).sum(axis=2)
        p10 = by_k[:, ::2].sum(axis=1)
        p5 = by_k.sum(axis=1)
        counts.append(np.column_stack((np.full(len(ix), p2), p5, p10)))
h = np.concatenate(profiles).astype(np.int8)
P = np.concatenate(counts).astype(np.int32)
orbit = np.concatenate(orbit_sizes).astype(np.int8)
s = 18*P[:, 2] - 3*P[:, 0] - 6*P[:, 1] + T
labeled = math.comb(30, 9) - 10*math.comb(19, 9)
assert int(orbit.sum()) == labeled
assert np.all(h.sum(axis=1) == 21)

# Independently check the score identity AND the profile lookup against
# literal enumeration for a 21-set, not just against another convolution.
A = [(x, y) for y in (0, 1) for x in range(10)] + [(0, 2)]
hist = Counter((sum(x for x, y in B) % 10, sum(y for x, y in B) % 10)
               for B in it.combinations(A, 10))
assert sum(hist.values()) == T and hist[0, 0] == 45
directions = sorted({min(((u*a) % 10, (u*b) % 10) for u in (1, 3, 7, 9))
                     for a, b in it.product(range(10), repeat=2)
                     if math.gcd(a, b, 10) == 1})
assert len(directions) == 18
scores = []
for a, b in directions:
    raw = Counter((a*x+b*y) % 10 for x, y in A)
    halves = [[raw[next(t for t in range(10) if t % 2 == z and t % 5 == j)]
               for j in range(5)] for z in range(2)]
    if sum(halves[0]) < sum(halves[1]):
        halves.reverse()
    rep = max(tuple(half[j] for half in halves for j in perm) for perm in perms)
    ix = np.flatnonzero((h == rep).all(axis=1))
    direct = [sum(v for (x, y), v in hist.items() if (a*x+b*y) % d == 0)
              for d in (2, 5, 10)]
    assert len(ix) == 1 and list(P[ix[0]]) == direct
    scores.append(int(s[ix[0]]))
assert sum(scores) == 180*hist[0, 0]

folder = tempfile.mkdtemp(prefix="harborth10_")
path = os.path.join(folder, "profiles.npz")
np.savez_compressed(path, h=h, P=P, s=s, orbit=orbit)
print("PROFILE_FILE", path)
print("labeled / affine classes:", labeled, len(h))
print("negative / zero / positive classes:", int((s < 0).sum()),
      int((s == 0).sum()), int((s > 0).sum()))
print("nonpositive labeled:", int(orbit[s <= 0].sum()))
i = int(s.argmin())
print("minimum score, CRT profile, (P2,P5,P10):", int(s[i]), h[i].tolist(), P[i].tolist())
print("nonpositive classes by largest row:", sorted(Counter(h[s <= 0].max(axis=1).tolist()).items()))
print("control: ten-subsets, N, sum of 18 scores:", T, hist[0, 0], sum(scores))
```
