```python
from collections import Counter
from functools import cache
from itertools import combinations
import numpy as np

p, n = 31, 30

def residues(mask):
    return {r for r in range(1, p) if mask >> (min(r, p-r)-1) & 1}

valid = set()
for mask in range(1 << 15):
    S = residues(mask)
    if not any((a+b) % p in S for a in S for b in S):
        valid.add(mask)
masks = sorted(m for m in valid if not any(
    (m | (1 << i)) in valid for i in range(15) if not (m >> i & 1)))
sets = [residues(m) for m in masks]
blue = np.array([[d not in S for d in range(p)] for S in sets])
print("sum-free masks:", len(valid), "maximal by |S|:", dict(sorted(Counter(map(len, sets)).items())))

def certify(order, S, length):
    def isblue(i, j):
        return (order[i]-order[j]) % p not in S

    # Directly enumerate possible next traversal vertices, with memoized counts.
    @cache
    def tails(last, lo, hi, high, needed):
        if needed == 0:
            return 1
        if hi-lo+1 < needed:
            return 0
        return sum(tails(j, lo if high else j+1, j-1 if high else hi,
                         not high, needed-1)
                   for j in range(lo, hi+1) if isblue(last, j))

    def count(k):
        return sum(tails(i, i+1, n-1, True, k-1) for i in range(n))

    counts = {k: count(k) for k in sorted({13, length, length+1})}
    assert counts[length] > 0 and counts[length+1] == 0
    i = next(i for i in range(n) if tails(i, i+1, n-1, True, length-1))
    path, lo, hi, high = [i], i+1, n-1, True
    while len(path) < length:
        for j in range(lo, hi+1):
            l, h = (lo, j-1) if high else (j+1, hi)
            if isblue(path[-1], j) and tails(j, l, h, not high, length-len(path)-1):
                path.append(j)
                lo, hi, high = l, h, not high
                break
        else:
            raise AssertionError("no witness extension")
    v = sorted(path)
    assert path == [v[t//2] if t % 2 == 0 else v[-1-t//2] for t in range(length)]
    triangles = sum(all(not isblue(i, j) for i, j in combinations(triple, 2))
                    for triple in combinations(range(n), 3))
    assert triangles == 0
    return triangles, counts, [order[i] for i in path]

for e in (1, 7, 29):
    base = [pow(t, e, p) for t in range(p)]
    assert len(set(base)) == p
    hist = np.zeros(n+1, dtype=np.int64)
    minimum = n+1
    for cut in range(p):
        seq = base[cut:] + base[:cut]
        orders = np.array([seq[:r] + seq[r+1:] for r in range(p)], dtype=np.int16)
        # Axes: maximal S, deletion position, interval start.
        # L/R are longest paths starting at the left/right endpoint,
        # respectively, taking the next vertex from the opposite side.
        L = np.ones((len(sets), p, n), dtype=np.uint8)
        R = L.copy()
        best = L[..., -1].copy()
        for span in range(1, n):
            edge = blue[:, (orders[:, span:] - orders[:, :-span]) % p]
            left, right = L[..., :-1], R[..., 1:]
            L = np.maximum(left, edge * (1 + right))
            R = np.maximum(right, edge * (1 + left))
            # Every possible least vertex occurs once with right boundary n-1.
            best = np.maximum(best, L[..., -1])
        hist += np.bincount(best.ravel(), minlength=n+1)
        z = int(best.min())
        if z < minimum:
            minimum = z
            s, r = map(int, np.argwhere(best == z)[0])
            witness = sets[s], cut, seq[r], orders[r].tolist()
    assert hist.sum() == len(sets) * p * p
    S, cut, deleted, order = witness
    triangles, counts, path = certify(order, S, minimum)
    print("e =", e, "minimum =", minimum, "configurations =", int(hist.sum()),
          "histogram =", {i: int(v) for i, v in enumerate(hist) if v})
    print("  S = +/-", sorted(d for d in S if d <= 15),
          "cut (first t) =", cut, "deleted residue =", deleted)
    print("  red triangles =", triangles, "blue AP counts by vertex length =", counts,
          "longest traversal (residues) =", path)
```
