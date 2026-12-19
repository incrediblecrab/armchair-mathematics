```python
from itertools import product, combinations
from collections import Counter
from math import comb
import numpy as np

def triples(q):
    return np.array(list(product(range(q), repeat=3)), dtype=np.int16)

v = triples(4)
cols = np.array(list(combinations(range(64), 3)))
p = ((v & 1) @ np.array([4, 2, 1]))[cols]
ok = ((p != 0).all(1) & (p[:,0] != p[:,1]) & (p[:,0] != p[:,2]) &
      (p[:,1] != p[:,2]) & ((p[:,0] ^ p[:,1] ^ p[:,2]) != 0))
roots = v[cols[ok]].transpose(0, 2, 1)
bits = np.array(list(product(range(2), repeat=9)), dtype=np.int16).reshape(-1,3,3)
masks = sorted(product(range(2), repeat=4), key=sum)

hard = None
for q in (4, 8, 16):
    y = triples(q)
    ys = y.sum(1, dtype=np.int16)
    t = np.array([q//2, 0, 0], dtype=np.int16)
    ordered = 168 * (q//2)**9
    if hard is None:
        batches = np.array_split(roots, 16)
        tested = len(roots)
    else:
        parents = hard
        batches = (A + (q//2)*bits for A in parents)
        tested = len(parents)*512
    # Every omitted lift inherits a bare solution by doubling all six
    # repeated counts; after doubling the first-coordinate parity is even.
    hist = Counter({0: ordered - 6*tested})
    hard = []
    forced = Counter()
    worst, example = -1, None
    for batch in batches:
        ds = (batch.sum(1, dtype=np.int16) - 1) % q
        for d in np.unique(ds, axis=0):
            B = batch[(ds == d).all(1)]
            rem = y @ d % q
            close = (B.sum(2, dtype=np.int16) + t) % q
            left = np.arange(len(B))
            for h,cu,f,cv in masks:
                if not len(left):
                    break
                m = h+cu+f+cv
                # Length modulo q forces d.y = m - sum(w).
                sw = 3*cu + (q//2)*(f+cv) + cv*(int(d.sum())+3)
                sel = (rem == (m-sw) % q)
                if m:
                    sel &= ((ys+h+cu+f) % 2 == 0)
                Y, s = y[sel], ys[sel]
                if not len(Y):
                    continue
                w = cu + f*t + cv*close[left]
                x = (-B[left] @ Y.T - w[:,:,None]) % q
                good = (x.sum(1, dtype=np.int16) + s + m == 3*q)
                if not m:
                    no = ~good.any(1)
                    hard.extend(B[left[no]])
                    if no.any():
                        # Coordinates identically zero on d.y=0, among
                        # the six repeated counts (x,y), ignoring parity.
                        ny = int((Y == 0).all(0).sum())
                        for nx in (x[no] == 0).all(2).sum(1):
                            forced[(int(nx), ny)] += 6
                    good &= ((s % 2) == 0)
                hit = good.any(1)
                hist[m] += 6*int(hit.sum())
                if hit.any() and m > worst:
                    worst, example = m, B[left[np.flatnonzero(hit)[0]]].copy()
                left = left[~hit]
            if len(left):
                hist["none"] += 6*len(left)
                worst, example = 5, B[left[0]].copy()
    assert sum(hist.values()) == ordered
    print("q =", q, "ordered =", ordered, "bare-doubling shortcut =", ordered-6*tested)
    print("minimum marks:", [hist[j] for j in (0,1,2,3,4,"none")],
          "no bare even ignoring parity:", 6*len(hard))
    print("forced-zero coordinate profile (x,y) for those matrices:", dict(sorted(forced.items())))
    if q == 8:
        assert 6*len(hard) == 3456 and hist[1] == 27648
    if hist["none"] or q == 16:
        break

# Count indexed subsequences independently of the congruence pruning.
A = example
weights = [comb(q-1, i) for i in range(q)]
N_by_marks = Counter()
for h,cu,f,cv in masks:
    w = cu + f*t + cv*((t+A.sum(1)) % q)
    X = (-y @ A.T - w) % q
    m = h+cu+f+cv
    hit = (X.sum(1)+ys+m == 3*q) & ((ys+h+cu+f) % 2 == 0)
    for row in np.hstack((X[hit], y[hit])).tolist():
        n = 1
        for i in row:
            n *= weights[i]
        N_by_marks[m] += n
assert (sum(N_by_marks.values()) == 0) == bool(hist["none"])
print("example rows:", A.tolist(), "length:", 6*q-2, "target:", 3*q)
print("indexed N by mark count:", [N_by_marks[j] for j in range(5)],
      "total:", sum(N_by_marks.values()))
```
