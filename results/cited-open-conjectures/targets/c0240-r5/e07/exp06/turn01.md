```python
from fractions import Fraction
from functools import lru_cache
import numpy as np

N = 33
FULL = (1 << N) - 1
STAR = 1 << 28
POPCOUNT = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)

def mask(points):
    return sum(1 << x for x in points)

def rotate(x, t):
    return ((x << t) & FULL) | (x >> (N - t))

def points(x):
    return tuple(i for i in range(N) if x >> i & 1)

def test(B, shifts):
    R = mask(shifts)
    T = [rotate(mask(B), t) for t in range(N)]
    U = 0
    for t in shifts:
        U |= T[t]
    assert mask(t for t in range(N) if T[t] & U == T[t]) == R

    # Start with every ground point present and witness 0 forced.
    # Omitting point p clears exactly the witness bits whose translates use p.
    keys = np.array([FULL], dtype=np.uint64)
    weights = np.array([1], dtype=np.int64)
    for p in range(N):
        if p in B:
            continue
        keep = mask(t for t in range(N) if not (T[t] >> p & 1))
        v = np.concatenate((keys, keys & np.uint64(keep)))
        order = np.argsort(v, kind="stable")
        v = v[order]
        starts = np.r_[0, 1 + np.flatnonzero(v[1:] != v[:-1])]
        weights = np.add.reduceat(weights[order % len(keys)], starts)
        keys = v[starts]
    assert int(weights.sum()) == STAR and np.all(keys & np.uint64(1))
    sizes = POPCOUNT[keys.view(np.uint8).reshape(-1, 8)].sum(axis=1, dtype=np.uint8)
    hist = [int(weights[sizes == j].sum()) for j in range(N + 1)]
    H = sum(Fraction(1, 1 << (x & ~T[0]).bit_count()) for x in T[1:])
    assert H * STAR == sum((j - 1) * hist[j] for j in range(1, N + 1))

    # All low-cardinality full signatures meeting R, with their multiplicities.
    low = {}
    for raw, w in zip(keys[sizes <= 3].tolist(), weights[sizes <= 3].tolist()):
        for t in shifts:
            q = rotate(raw, t)
            if q in low:
                assert low[q] == w
            low[q] = w
    assert low[R] > 0

    @lru_cache(None)
    def ground_union(q):
        if not q:
            return 0
        bit = q & -q
        return T[bit.bit_length() - 1] | ground_union(q ^ bit)

    @lru_cache(None)
    def hit(q):
        # Inclusion-exclusion: number of S containing at least one B+t, t in q.
        total, sub = 0, q
        while sub:
            count = 1 << (N - ground_union(sub).bit_count())
            total += count if sub.bit_count() % 2 else -count
            sub = (sub - 1) & q
        return total

    tiny = [(q, w) for q, w in low.items() if q.bit_count() < 3]
    triples = {q: w for q, w in low.items() if q.bit_count() == 3}
    pool = hit(R) - sum(w for q, w in tiny)
    only_R = pool - sum(triples.values()) + triples[R]
    by_common = {1: [], 2: []}
    for Q in triples:
        if Q == R:
            continue
        bound = hit(R) + hit(Q) - hit(R | Q)
        bound -= sum(w for q, w in tiny if q & Q)
        by_common[(R & Q).bit_count()].append((bound, Q))
    print("B", B, "R", shifts, "U", points(U), "star", STAR)
    print("distinct star signatures", len(keys), "H", H,
          "star tail >=3", sum(hist[3:]), "star tail >=4", sum(hist[4:]))
    print("pinned >=3 pool", pool, "weight exactly R", triples[R],
          "only-R-triple branch upper bound", only_R)
    upper = only_R
    for common, rows in by_common.items():
        if rows:
            best, q = max(rows)
            print("common", common, "second triples", len(rows), "max exact pool",
                  best, "at Q", points(q), "branches above star",
                  sum(w > STAR for w, _ in rows))
            upper = max(upper, best)
    print("overall pinned minimum-triple upper bound", min(pool, upper), flush=True)

test((0, 1, 4, 9, 11), (0, 11, 22))
test((0, 1, 5, 10, 12), (0, 5, 10))
```
