```python
from itertools import combinations, combinations_with_replacement, pairwise, product
from collections import Counter
import numpy as np

# Determine the largest avoiding coloring in the two-run family itself.
# Bit h indexes a matrix triple; a Python integer tests all 4096 triples at once.
codes = np.array(list(product(range(16), repeat=3)))
M = ((np.arange(16)[:, None] >> np.arange(4)) & 1).astype(np.uint8).reshape(16, 2, 2)
T = M[codes]
Q = (T[:, 0] @ T[:, 1] @ T[:, 2]) != 0
qc = Q.reshape(-1, 4) @ (1 << np.arange(4))
def complexity(h):
    mats = (*map(int, codes[h]), int(qc[h]))
    return (sum(min(v.bit_count(), 4-v.bit_count()) for v in mats), len(set(mats)), mats)
order = sorted(range(4096), key=complexity)
codes, T, Q = codes[order], T[order], Q[order]
full = (1 << 4096) - 1
def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

red = [[0]*8 for _ in range(8)]
for x in range(8):
    for y in range(x, 8):
        s, r = divmod(x, 2)
        t, c = divmod(y, 2)
        if s == t:
            mask = full
        elif t == s+1:
            mask = pack(T[:, s, r, c] == 0)
        elif t-s == 3:
            mask = pack(Q[:, r, c])
        else:
            mask = 0
        red[x][y] = red[y][x] = mask

def orientations(k):
    p = tuple(i//2 if i%2 == 0 else k-1-i//2 for i in range(k))
    return p, tuple(k-1-x for x in p)

# Every increasing injection induces a nondecreasing sequence of run IDs.
# It exists exactly when its multiplicities fit the eight run sizes.
tests = []
for seq in combinations_with_replacement(range(8), 7):
    mask = 0
    for p in orientations(7):
        have = full
        for i, j in pairwise(p):
            have &= red[seq[i]][seq[j]]
        mask |= have
    if mask:
        tests.append((tuple(seq.count(r) for r in range(8)), mask))
tests.sort(key=lambda item: -item[1].bit_count())
need = np.array([w for w, _ in tests], dtype=np.uint8)
bad = [mask for _, mask in tests]

for n in (21, 20, 19, 18):
    by_sizes = Counter()
    best = None
    splits = surviving_splits = 0
    for sizes in product(range(2, 7), repeat=4):
        if sum(sizes) != n:
            continue
        for cuts in product(*(range(1, s) for s in sizes)):
            w = tuple(v for s, c in zip(sizes, cuts) for v in (c, s-c))
            splits += 1
            invalid = 0
            for i in np.flatnonzero((need <= w).all(axis=1)):
                invalid |= bad[i]
                if invalid == full:
                    break
            good = full ^ invalid
            if good:
                surviving_splits += 1
                by_sizes[sizes] += good.bit_count()
                h = (good & -good).bit_length()-1
                if best is None or (h, w) < best:
                    best = h, w
    print("n:", n, "ordered two-run parameterizations:", splits*4096,
          "avoiding:", sum(by_sizes.values()), "surviving weight assignments:",
          surviving_splits, "avoiding counts by layer sizes:", dict(by_sizes), flush=True)
    if best is None:
        continue
    h, w = best
    runs = np.repeat(np.arange(8), w)
    bit = 1 << h
    adj = np.array([[bool(red[x][y] & bit) for y in runs] for x in runs])
    np.fill_diagonal(adj, False)
    print("Witness run sizes:", w, "successive blue matrices:", T[h].tolist(),
          "closing red matrix:", Q[h].astype(int).tolist())
    for k in (6, 7):
        s = np.array(list(combinations(range(n), k)))
        out = [int(adj[s[:, p[:-1]], s[:, p[1:]]].all(axis=1).sum())
               for p in orientations(k)]
        print("Red path order", k, "identity/reflection counts:", out,
              "over", len(s), "subsets")
        if k == 7:
            assert out == [0, 0]
    t = np.array(list(combinations(range(n), 4)))
    blue4 = int((~adj[t, np.roll(t, -1, axis=1)]).all(axis=1).sum())
    print("Blue monotone 4-cycles:", blue4, "over", len(t), "subsets")
    assert blue4 == 0
    break
```
