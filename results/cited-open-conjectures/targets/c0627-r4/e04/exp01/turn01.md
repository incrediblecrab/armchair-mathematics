```python
from itertools import combinations, product
from math import comb, prod
import numpy as np

def census(d):
    n = 3**d
    powers = 3**np.arange(d)
    ids = np.arange(n)
    xyz = (ids[:, None] // powers) % 3
    add = ((xyz[:, None, :] + xyz[None, :, :]) % 3) @ powers
    neg = ((-xyz) % 3) @ powers
    third = neg[add]
    minus_multiple = np.array([np.zeros(n, dtype=int), neg, ids])
    frame = (0, *map(int, powers))
    forbidden = set(frame) | {int(third[x, y]) for x, y in combinations(frame, 2)}
    candidates = [x for x in range(n) if x not in forbidden]

    # D[j,t,s] counts coefficient patterns of length t and residue sum s.
    # Channels 0..6 limit the indicated prefix point to one triple;
    # channel 7 leaves the entire seven-point prefix unrestricted.
    def extend(D, x, i):
        E = D.copy()
        E[:, 1:] += D[:, :-1][:, :, add[neg[x]]]
        two = D[:, :-2][:, :, add[x]]
        E[:, 2:] += two
        E[i, 2:] -= two[i]
        return E

    D = np.zeros((8, 13, n), dtype=np.int32)
    D[:, 0, 0] = 1
    for i, x in enumerate(frame):
        D = extend(D, x, i)

    histogram = np.zeros(3**9 + 1, dtype=np.int64)
    caps = 0
    best = None
    misses = []

    def visit(P, options, D):
        nonlocal caps, best
        if len(options) < 9 - len(P):
            return
        if len(P) < 7:
            for i, x in enumerate(options):
                if len(options) - i < 9 - len(P):
                    break
                banned = {int(third[x, y]) for y in P}
                rest = [y for y in options[i+1:] if y not in banned]
                if len(rest) >= 8 - len(P):
                    visit(P + (x,), rest, extend(D, x, len(P)))
            return

        u, v = np.array(list(combinations(options, 2)), dtype=int).T
        keep = ~np.isin(third[u, v], P)
        u, v = u[keep], v[keep]
        if not len(u):
            return
        caps += len(u)
        counts = np.zeros((9, len(u)), dtype=np.int32)
        for e, f in product(range(3), repeat=2):
            s = add[minus_multiple[e, u], minus_multiple[f, v]]
            t = 12 - e - f
            counts[:7] += D[:7, t, :][:, s]
            if e <= 1:
                counts[7] += D[7, t, s]
            if f <= 1:
                counts[8] += D[7, t, s]

        h = np.bincount(counts.ravel())
        histogram[:len(h)] += h
        j, i = np.unravel_index(counts.argmin(), counts.shape)
        value = int(counts[j, i])
        if best is None or value < best[0]:
            best = (value, P + (int(u[i]), int(v[i])), int(j))
        if len(misses) < 5:
            for j, i in zip(*np.where(counts == 0)):
                misses.append((P + (int(u[i]), int(v[i])), int(j)))
                if len(misses) == 5:
                    break

    visit(frame, candidates, D)
    assert histogram.sum() == 9 * caps
    print(f"d={d} frame-normalized caps={caps} labeled cases={9*caps} "
          f"misses={histogram[0]}", flush=True)
    if not caps:
        return
    print("pattern-count histogram (count,frequency):",
          [(int(i), int(histogram[i])) for i in np.flatnonzero(histogram)])
    value, P, j = best
    points = xyz[list(P)]
    m = [4 if i == j else 8 for i in range(9)]
    # Independent direct check of the minimum example; binomial weights
    # count indexed subsequences with triple-multiple point counts.
    witnesses = []
    indexed = 0
    for c in product(*(range(1 + b//3) for b in m)):
        if sum(c) == 12 and not np.any((np.array(c) @ points) % 3):
            witnesses.append(c)
            indexed += prod(comb(b, 3*h) for b, h in zip(m, c))
    assert len(witnesses) == value
    print("minimum example:", points.tolist(), "singleton index (0-based):", j,
          "patterns:", value, "first witness:", next(iter(witnesses), None),
          "indexed triple-multiple count for m_j=4, others=8:", indexed)
    for P, j in misses:
        print("RESIDUE MISS (not a lifted counterexample):", xyz[list(P)].tolist(), j)

for d in (2, 3, 4):
    census(d)
```
