```python
from itertools import combinations
from collections import Counter
import numpy as np

# For a tableau row-content displacement X, compute the changes of all LR
# slacks. Row and letter totals are fixed. The inner-shape gaps in the
# column inequalities are constants, so they disappear on taking changes.
def slack(X):
    n = len(X)
    row = X.cumsum(axis=1)
    col = X.cumsum(axis=0)
    above = np.pad(row[:-1, :-1], ((0, 0), (1, 0)))
    before = np.pad(col[:-1, :-1], ((1, 0), (0, 0)))
    return np.concatenate((X[np.tril_indices(n)],
                           (above - row[1:]).ravel(),
                           (before - col[:, 1:]).ravel())).astype(np.int8)

def mask(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def screen(n):
    names, moves = [], []
    for r, s in combinations(range(n), 2):
        for i, j in combinations(range(r + 1), 2):
            X = np.zeros((n, n), dtype=np.int8)
            X[r, i] = X[s, j] = 1
            X[r, j] = X[s, i] = -1
            names.append((r+1, s+1, i+1, j+1))
            moves.append(slack(X))
    moves = np.array(moves)
    # A canonically oriented rectangle never decreases any LR slack by 2.
    assert moves.min() == -1 and moves.max() <= 2
    signed_masks = [(mask(w < 0), mask(w < -1), k)
                    for k, u in enumerate(moves) for w in (u, -u)]

    # If 2A +/- V are tableaux, the integral slack at A is at least
    # L=ceil(|slack(V)|/2) componentwise. A move W with slack(W)>=-L
    # gives an actual base tableau A+W, independently of partition sizes.
    def safe_rectangles(L, stop=2):
        missing1, missing2 = ~mask(L >= 1), ~mask(L >= 2)
        found = set()
        for neg1, neg2, k in signed_masks:
            if not (neg1 & missing1 or neg2 & missing2):
                found.add(k)
                if len(found) == stop:
                    break
        return found

    tally = Counter()
    unresolved = []
    for a, b in combinations(range(len(moves)), 2):
        for sign in (1, -1):
            v = moves[a] + sign*moves[b]
            # Count presentations rather than distinct V. V=R and V=2R
            # already force an independent base rectangle if U is not parallel.
            if v.min() >= -1 or v.max() <= 1:
                tally["one orientation of V feasible at base"] += 1
                continue
            L = (np.abs(v) + 1)//2
            found = safe_rectangles(L)
            if len(found) >= 2:
                tally["two independent base rectangles"] += 1
                continue
            if len(found) == 1:
                k, = found
                # Unless U is this very rectangle, we already have a fourth
                # base point. If it is, both signs of U supply extra slack.
                L = np.maximum(L, np.abs(moves[k]))
                if np.all(v >= -L) or np.all(-v >= -L):
                    tally["V feasible after marking forced U"] += 1
                    continue
                if len(safe_rectangles(L)) >= 2:
                    tally["second rectangle after marking forced U"] += 1
                    continue
            key = "unresolved: " + str(len(found)) + " forced rectangle(s)"
            tally[key] += 1
            if len(unresolved) < 3:
                unresolved.append((names[a], sign, names[b],
                                   [names[k] for k in sorted(found)]))
    assert sum(tally.values()) == len(moves)*(len(moves)-1)
    print("rank", n, "rectangles", len(moves), "signed pair presentations",
          sum(tally.values()), dict(tally), "first unresolved", unresolved, flush=True)

for n in (6, 7, 8, 9):
    screen(n)
```
