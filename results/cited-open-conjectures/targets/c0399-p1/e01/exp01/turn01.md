```python
from collections import Counter
from itertools import product
import numpy as np

V = list(product(range(1, 7), range(1, 6)))
idx = {v: k for k, v in enumerate(V)}
D = {1: (2,), 2: (1, 3), 3: (2, 4), 4: (3, 5, 6), 5: (4,), 6: (4,)}
depth = (0, 1, 2, 3, 4, 4)

def mate(v):
    i, j = v
    return (11 - i if i >= 5 else i, 6 - j)

reps = sorted({min(v, mate(v)) for v in V})
orbit = [reps.index(min(v, mate(v))) for v in V]
ri = [idx[v] for v in reps]
fi = [idx[(i, 3)] for i in range(1, 5)]
fo = [orbit[k] for k in fi]
assert len(reps) == 17 and [v for v in V if v == mate(v)] == [V[k] for k in fi]

G = [[idx[u, j] for u in D[i]] for i, j in V]
A = [[idx[i, w] for w in (j-1, j+1) if 1 <= w <= 5] for i, j in V]
color = [(depth[i-1] + j-1) % 2 for i, j in V]  # 0 is black
belt = [[k for k in range(30) if color[k] == c] for c in (0, 1)]
assert all(color[u] != color[k] for k in range(30) for u in G[k] + A[k])

rng = np.random.default_rng(18031605)
N = 4096
Fhist, tuples = Counter(), Counter()
best = None
print("Orbit order:", reps)
for signs in product((-1, 1), repeat=4):
    hist = Counter()
    for mode in ("equal magnitudes", "varied magnitudes"):
        labels = rng.integers(-10000, 10001, size=(17, N), dtype=np.int64)
        magnitude = 1 if mode == "equal magnitudes" else rng.integers(1, 9, size=(4, N))
        labels[fo] += 10**6 * np.array(signs)[:, None] * magnitude
        initial = labels[orbit]
        x = initial.copy()
        red = np.zeros((30, N), dtype=np.int16)
        mingap = np.full(N, 2**62, dtype=np.int64)
        for _ in range(16):
            for side in belt:
                # A gap uses at most five old labels; an update uses at most four.
                assert np.max(np.abs(x)) < 2**60
                for k in side:
                    g = sum(x[u] for u in G[k])
                    a = sum(x[u] for u in A[k])
                    gap = g - a
                    np.minimum(mingap, np.abs(gap), out=mingap)
                    red[k] += gap > 0
                    x[k] = np.maximum(g, a) - x[k]
        assert np.array_equal(x, initial)
        assert np.array_equal(red, red[[idx[mate(v)] for v in V]])
        ok = mingap > 0
        up, fold, F = red.sum(axis=0), red[ri].sum(axis=0), red[fi].sum(axis=0)
        assert np.all(up[ok] == 300) and np.all(2*fold == up + F)
        hist.update(F[ok].tolist())
        tuples.update(map(tuple, red[fi][:, ok].T.tolist()))
        ix = np.flatnonzero(ok)
        if ix.size:
            k = int(ix[np.argmax(np.abs(F[ix] - 40))])
            score = abs(int(F[k]) - 40)
            if best is None or score > best[0]:
                best = (score, labels[:, k].tolist(), red[ri, k].tolist(),
                        int(mingap[k]), signs, mode)
    Fhist.update(hist)
    print("signs", signs, "generic", hist.total(), "tied", 2*N-hist.total(),
          "F histogram", dict(sorted(hist.items())))

print("Total tested:", 32*N, "generic:", Fhist.total(), "F histogram:", dict(sorted(Fhist.items())))
print("Distinct fixed-count tuples:", len(tuples), "most frequent:", tuples.most_common(5))

if best is not None:
    score, initial, expected_red, expected_gap, signs, mode = best
    # Independent replay on the 17 orbits, with Python integers. Keep repeated
    # neighbor indices: they are the folded column multiplicities in (2.2).
    x = initial.copy()
    counts = [0]*17
    masks, returns = [], []
    minimum = None
    for r in range(1, 17):
        mask = 0
        for c in (0, 1):
            old = x.copy()
            for q, k in enumerate(ri):
                if color[k] != c:
                    continue
                g = sum(old[orbit[u]] for u in G[k])
                a = sum(old[orbit[u]] for u in A[k])
                gap = g - a
                assert gap != 0
                minimum = abs(gap) if minimum is None else min(minimum, abs(gap))
                counts[q] += int(gap > 0)
                mask |= int(gap > 0) << q
                x[q] = max(g, a) - old[q]
        masks.append(hex(mask))
        if x == initial:
            returns.append(r)
    assert counts == expected_red and minimum == expected_gap and x == initial
    print("Counterexample" if score else "Representative matching prediction",
          "signs:", signs, "mode:", mode)
    print("Initial orbit labels:", initial)
    print("Final orbit labels:", x, "return rounds:", returns)
    print("Fixed counts in order (1,3)..(4,3):", [counts[q] for q in fo])
    print("F:", sum(counts[q] for q in fo), "folded red:", sum(counts),
          "upstairs red:", sum(counts[q] for q in orbit), "minimum absolute gap:", minimum)
    print("Folded red masks, bit 0 = first orbit:", masks)
```
