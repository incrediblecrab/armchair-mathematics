```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

def scan(n):
    identity = tuple(range(1, n + 1))
    pairs = list(combinations(range(n), 2))
    T = [(i, j, h) for i, j in pairs for h in (1, -1)]
    S = [(i, i + 1, 1) for i in range(n - 1)] + [(n - 2, n - 1, -1)]
    J = [s for s in S if s != S[n - 3]]
    R = len(T)

    # A window lists the signed images of e_1,...,e_n.
    def right(u, t):
        i, j, h = t
        v = list(u)
        v[i], v[j] = h * u[j], h * u[i]
        return tuple(v)

    def left(u, t):
        i, j, h = t
        i, j = i + 1, j + 1
        return tuple((h * j if k > 0 else -h * j) if abs(k) == i else
                     (h * i if k > 0 else -h * i) if abs(k) == j else k
                     for k in u)

    def length(u):
        # Count positive roots e_i +/- e_j sent to negative roots.
        return sum(1 if abs(u[i]) > abs(u[j]) else 2 * (u[i] < 0)
                   for i, j in pairs)

    def descent(u, s):
        i, j, h = s
        return u[i] < 0 if abs(u[i]) < abs(u[j]) else h * u[j] > 0

    def w0times(u):
        return tuple(k if n % 2 and abs(k) == n else -k for k in u)

    # BFS in the weight orbit gives a shortest word to each coset.
    lam = (1,) * (n - 2) + (0, 0)
    weights, reps, L, parent = [lam], [identity], [0], [None]
    index = {lam: 0}
    for b, mu in enumerate(weights):
        for k, s in enumerate(S):
            nu = right(mu, s)
            if nu not in index:
                index[nu] = len(weights)
                weights.append(nu)
                reps.append(left(reps[b], s))
                L.append(L[b] + 1)
                parent.append((b, k))
    N = len(weights)
    assert N == comb(n, 2) * 2**(n - 2)
    assert all(length(u) == l and not any(descent(u, s) for s in J)
               for u, l in zip(reps, L))
    L = np.array(L, dtype=np.int16)
    proj = np.array([[index[right(mu, t)] for t in T] for mu in weights],
                    dtype=np.int32)
    simple = [T.index(s) for s in S]

    # Subwords of b=s*p either omit s or act by s on a subword of p.
    down = np.zeros((N, N), dtype=bool)
    down[0, 0] = True
    for b in range(1, N):
        p, k = parent[b]
        down[b] = down[p] | down[p, proj[:, simple[k]]]
    le = np.ascontiguousarray(down.T)

    shorter = np.zeros_like(proj, dtype=bool)
    eligible = np.zeros_like(shorter)
    for b, u in enumerate(reps):
        for k, t in enumerate(T):
            v = left(u, t)
            c = proj[b, k]
            shorter[b, k] = length(v) < L[b]
            eligible[b, k] = shorter[b, k] and v == reps[c]
    covers = eligible & (L[:, None] == L[proj] + 1)
    # Independent order check using actual length-one reflection edges.
    for b in range(N):
        lower = down[proj[b, covers[b]]].any(axis=0)
        lower[b] = True
        assert np.array_equal(lower, down[b])

    def bits(row):
        return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

    ideals = [bits(row) for row in down]
    stats, hist = Counter(), Counter()
    best = None
    for a in range(N):
        inside = le[a]
        d = inside[proj].sum(axis=1, dtype=np.int16)
        q = d - (R - L[a])
        assert q[a] == 0 and np.all(q[inside] >= 0)
        positive = inside & (q > 0)
        pmask = bits(positive)
        zero = np.flatnonzero(inside & (q == 0))
        bs = np.array([b for b in zero if ideals[b] & pmask], dtype=np.int32)
        stats["comparable"] += int(inside.sum())
        stats["zero"] += len(zero)
        stats["decisive"] += len(bs)
        if not len(bs):
            continue
        positive_target = positive[proj[bs]]
        detectors = eligible[bs] & positive_target
        counts = detectors.sum(axis=1)
        fullcounts = (shorter[bs] & positive_target).sum(axis=1)
        covercounts = (covers[bs] & positive_target).sum(axis=1)
        simplecounts = detectors[:, simple].sum(axis=1)
        hist.update(map(int, counts))
        stats["lose_positive_neighbors"] += int((counts < fullcounts).sum())
        stats["no_positive_cover"] += int((covercounts == 0).sum())
        stats["no_positive_simple_left"] += int((simplecounts == 0).sum())
        for j, b in enumerate(bs):
            key = (int(counts[j]), int(covercounts[j]), int(simplecounts[j]),
                   -int(fullcounts[j]))
            if best is None or key < best[0]:
                mask = ideals[b] & pmask
                c = (mask & -mask).bit_length() - 1
                best = (key, a, int(b), c, int(d[c]))
    print("D", n, "tops", N, "reflections", R, "stats", dict(stats),
          "eligible_positive_detector_histogram", sorted(hist.items()), flush=True)
    if best is None:
        return

    # Direct recount for a failure, or for the closest miss. This part uses
    # full windows, right reflections, and full-group Bruhat lifting only.
    @lru_cache(None)
    def stripping(v):
        steps = []
        while v != identity:
            s = next(s for s in S if descent(v, s))
            v = right(v, s)
            steps.append(s)
        return tuple(steps)

    def below(u, v):
        for s in stripping(v):
            if descent(u, s):
                u = right(u, s)
        return u == identity

    key, a, b, c, dc = best
    w, x, z = [w0times(reps[i]) for i in (a, b, c)]
    def degree(u):
        return sum(below(right(u, t), w) for t in T)

    assert all(all(descent(u, s) for s in J) for u in (w, x, z))
    assert below(x, z) and below(z, w)
    lw, dx, dz = length(w), degree(x), degree(z)
    assert dx == lw == R - L[a] and dz == dc > lw
    neighbors = []
    fullpos = 0
    for i, j, h in T:
        y = right(x, (i, j, h))
        if length(y) <= length(x) or not below(y, w):
            continue
        dy = degree(y)
        fullpos += dy > lw
        if all(descent(y, s) for s in J):
            neighbors.append(((i + 1, j + 1, h), y, dy))
    assert sum(dy > lw for _, _, dy in neighbors) == key[0]
    assert fullpos == -key[3]
    print("COUNTEREXAMPLE" if key[0] == 0 else "CLOSEST MISS",
          "D", n, "J", [i + 1 for i, s in enumerate(S) if s in J],
          "a,b,c", [reps[i] for i in (a, b, c)], "w,x,z", (w, x, z),
          "length(w),d(x),d(z)", (lw, dx, dz),
          "full_positive_upward", fullpos,
          "all_eligible_upward_(right_reflection,window,degree)", neighbors,
          flush=True)

for n in (6, 7, 8):
    scan(n)
```
