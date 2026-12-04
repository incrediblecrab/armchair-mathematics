```python
import itertools as it
import math
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np

P = 3 ** np.arange(4, dtype=np.int16)
V = (np.arange(81, dtype=np.int16)[:, None] // P) % 3
ADD = ((V[:, None] + V[None, :]) % 3) @ P
SUB = ((V[None, :] - V[:, None]) % 3) @ P  # SUB[a,x] = x-a
THIRD = ((-V[:, None] - V[None, :]) % 3) @ P

def extensions(A, size=81):
    ok = np.ones(size, dtype=bool)
    ok[THIRD[np.ix_(A, A)]] = False  # diagonal excludes the old points
    return np.flatnonzero(ok)

def inverse3(M):
    n = len(M)
    X = np.concatenate((M.copy(), np.eye(n, dtype=np.int16)), axis=1)
    for i in range(n):
        j = i + int(np.flatnonzero(X[i:, i])[0])
        X[[i, j]] = X[[j, i]]
        row = (X[i] * X[i, i]) % 3
        X = (X - X[:, i, None] * row) % 3
        X[i] = row
    return X[:, n:]

@lru_cache(maxsize=256)
def frame_images(ranges):
    F = np.empty((1, 0), dtype=np.int16)
    for lo, hi in ranges:
        v = np.arange(lo, hi, dtype=np.int16)
        r, c = np.nonzero(~(F[:, :, None] == v).any(axis=1))
        F = np.column_stack((F[r], v[c]))
    return F

def cap_levels(d):
    size = 3**d
    coords = V[:size, :d]
    dirs = np.array([a for a in coords[1:] if a[np.flatnonzero(a)[0]] == 1])
    heights = (coords @ dirs.T) % 3
    di = np.arange(len(dirs))
    level = [(0,) + tuple(map(int, P[:d]))]
    for n in range(d + 1, 12):
        yield n, level
        if n == 11 or not level:
            return
        buckets = defaultdict(list)
        seen = set()
        nxt = []
        for parent in level:
            for x in extensions(parent, size):
                A = tuple(sorted((*parent, int(x))))
                if A in seen:
                    continue
                seen.add(A)
                H = heights[list(A)]
                ct = np.stack([(H == j).sum(axis=0) for j in range(3)])
                sig = 16 * ct + np.minimum(np.roll(ct, 1, axis=0), np.roll(ct, -1, axis=0))
                colors = [r.tobytes() for r in np.sort(sig[H, di], axis=1).astype(np.uint8)]
                order = sorted(range(len(A)), key=colors.__getitem__)
                key = tuple(colors[i] for i in order)
                Y = coords[[A[i] for i in order]]
                target = np.array(A)
                equivalent = False
                for beta, ranges in buckets[key]:
                    images = frame_images(ranges)
                    for start in range(0, len(images), 256):
                        f = images[start:start + 256]
                        ids = ((beta @ Y[f]) % 3) @ P[:d]
                        if (np.sort(ids, axis=1) == target).all(axis=1).any():
                            equivalent = True
                            break
                    if equivalent:
                        break
                if equivalent:
                    continue
                # Store an affine frame and the coordinates of the entire cap
                # in it. Fingerprints alone are never used to merge two caps.
                count = Counter(key)
                h = np.column_stack((np.ones(len(A), dtype=np.int16), Y))
                pivots, frame = [], []
                for i in sorted(range(len(A)), key=lambda j: (count[key[j]], key[j], j)):
                    z = h[i].copy()
                    for p, row in pivots:
                        z = (z - z[p] * row) % 3
                    if z.any():
                        p = int(np.flatnonzero(z)[0])
                        pivots.append((p, (z * z[p]) % 3))
                        frame.append(i)
                        if len(frame) == d + 1:
                            break
                assert len(frame) == d + 1
                beta = (h @ inverse3(h[frame])) % 3
                assert np.array_equal((beta @ h[frame]) % 3, h)
                ranges = tuple((key.index(key[i]), key.index(key[i]) + count[key[i]]) for i in frame)
                buckets[key].append((beta, ranges))
                nxt.append(A)
        level = nxt

caps = defaultdict(list)
for d in range(1, 5):
    counts = {}
    for n, level in cap_levels(d):
        if n >= 8:
            caps[n].extend(level)
            counts[n] = len(level)
    print("affine dimension", d, "unweighted cap orbits", counts, flush=True)

@lru_cache(None)
def patterns(n, h):
    rows, positive, doubled = [], [], []
    for row in it.combinations_with_replacement(range(n), h):
        p = b = 0
        for i in row:
            bit = 1 << i
            if b & bit:
                break
            b |= p & bit
            p |= bit
        else:
            rows.append(row)
            positive.append(p)
            doubled.append(b)
    return (np.array(rows, dtype=np.int16), np.array(positive, dtype=np.int32),
            np.array(doubled, dtype=np.int32))

@lru_cache(None)
def placements(n, b):
    I = np.array(list(it.combinations(range(n), b)), dtype=np.int16)
    return I, (1 << I.astype(np.int32)).sum(axis=1)

def sums_for(A, rows):
    return (V[np.asarray(A)[rows]].sum(axis=1) % 3) @ P

def zero12_misses(A, b):
    n = len(A)
    I, M = placements(n, b)
    X = V[list(A)]
    target = ((X.sum(axis=0) + X[I].sum(axis=1)) % 3) @ P
    rows, _, req = patterns(n, n + b - 12)
    sums = sums_for(A, rows)
    simple = np.bincount(sums[req == 0], minlength=81) > 0
    pending = np.flatnonzero(~simple[target])
    misses = []
    for t in np.unique(target[pending]):
        ix = pending[target[pending] == t]
        need = req[sums == t]
        good = ((M[ix, None] & need) == need).any(axis=1)
        misses.extend(int(m) for m in M[ix[~good]])
    return misses

all_misses = {}
for n, b in [(8, 8), (9, 7), (10, 6), (11, 5)]:
    misses = [(A, m) for A in caps[n] for m in zero12_misses(A, b)]
    all_misses[n, b] = misses
    print("profile", (n, b), "placements", len(caps[n]) * math.comb(n, b),
          "twelve-token misses", len(misses), flush=True)

# A surviving 12-subset must use the new token. Its complement consists
# of five parent tokens and must sum to the extended token total.
extended = []
attempts = 0
for A, m in all_misses[10, 6]:
    rows, _, req = patterns(10, 5)
    sums = sums_for(A, rows[(req & m) == req])
    reach = np.bincount(sums, minlength=81) > 0
    X = V[list(A)]
    D = [i for i in range(10) if m >> i & 1]
    total = int(((X.sum(axis=0) + X[D].sum(axis=0)) % 3) @ P)
    ext = extensions(A)
    attempts += len(ext)
    extended.extend(((*A, int(x)), m) for x in ext[~reach[ADD[total, ext]]])
all_misses[11, 6] = extended
print("profile (11,6) parent-miss/singleton extensions", attempts,
      "twelve-token misses", len(extended), flush=True)

POP = np.array([i.bit_count() for i in range(1 << 11)], dtype=np.int32)

@lru_cache(None)
def six_test(A, deficit):
    n = len(A)
    rows, p, b = patterns(n, 6)
    zero = sums_for(A, rows) == 0
    p, b = p[zero], b[zero]
    deficits, dp, db = patterns(n, deficit)
    # A twice-needed point tolerates no deficit; any needed point
    # tolerates no double deficit. Only a singleton at capacity 2
    # has two indexed realizations.
    fits = ((dp[:, None] & b) == 0) & ((db[:, None] & p) == 0)
    ways = 1 << POP[(p ^ b) & ~dp[:, None]]
    num = (fits * ways).sum(axis=1)
    ix = int(num.argmin())
    return len(num), int(num[ix]), tuple(map(int, deficits[ix])), int((num == 0).sum())

def ten_test(A, m):
    tokens = [a for i, a in enumerate(A) for _ in range(1 + ((m >> i) & 1))]
    dp = np.zeros((11, 81), dtype=np.int64)
    dp[0, 0] = 1
    for a in tokens:
        dp[1:] += dp[:-1, SUB[a]]
    assert dp[10].sum() == math.comb(len(tokens), 10)
    return int(np.count_nonzero(dp[10])), int(dp[10].min())

hard = None
for (n, b), misses in all_misses.items():
    deficit = 22 - (68 - 3 * (n + b))
    mincov, minten, minsix, minprod = 81, None, None, None
    tests = failed = 0
    for A, m in misses:
        coverage, ten = ten_test(A, m)
        cases, six, worst, bad = six_test(A, deficit)
        tests += cases
        failed += cases if coverage != 81 else bad
        mincov = min(mincov, coverage)
        minten = ten if minten is None else min(minten, ten)
        minsix = six if minsix is None else min(minsix, six)
        prod = ten * six
        minprod = prod if minprod is None else min(minprod, prod)
        if prod == 0 and failed <= 5000:
            print("unresolved carrier case", (n, b), A, m, worst, coverage, bad, flush=True)
        if n == 11 and (hard is None or prod < hard[0]):
            hard = prod, A, m, worst
    print("rescue", (n, b), "maximal deficit placements", tests, "uncertified", failed,
          "min(coverage, ten count, six count, product) respectively",
          (mincov, minten, minsix, minprod) if misses else None, flush=True)

if hard is not None:
    bound, A, m, worst = hard
    mult = [3 * (1 + (m >> i & 1)) + 2 - worst.count(i) for i in range(11)]
    assert sum(mult) == 68
    # Independent unrestricted indexed DP on the standard lifts of one
    # extremal carrier case. Python integers avoid any overflow assumption.
    P9 = 9 ** np.arange(4, dtype=np.int32)
    G = (np.arange(9**4, dtype=np.int32)[:, None] // P9) % 9
    dp = np.zeros((37, len(G)), dtype=object)
    dp[0, 0] = 1
    for a, copies in zip(A, mult):
        source = ((G - V[a]) % 9) @ P9
        for _ in range(copies):
            dp[1:] += dp[:-1, source]
    assert sum(dp[36]) == math.comb(68, 36)
    print("eleven-point control; coordinates", V[list(A)].tolist(), "multiplicities", mult,
          "uniform lower bound", bound, "unrestricted indexed N_36", dp[36, 0], flush=True)
```
