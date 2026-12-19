```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def digits(b):
    return np.indices((b,) * 6, dtype=np.int16).reshape(6, -1).T.copy()

def profiles(b, family):
    y = digits(b)
    pairs = list(combinations(range(4), 2))
    inc = np.zeros((6, 4), dtype=np.int16)
    for t, (i, j) in enumerate(pairs):
        inc[t, i] = 1 if family == "pairs" else -1
        inc[t, j] = 1
    s = y.sum(axis=1, dtype=np.int32)
    if family == "pairs":
        z = (-s * pow(3, -1, b)) % b
        u = (-y @ inc - z[:, None]) % b
    else:
        u = (-y @ inc) % b
        z = (-s - u.sum(axis=1)) % b
    x = np.column_stack((y, u, z)).astype(np.int16)
    length = x.sum(axis=1)
    assert np.all(length % b == 0)
    assert not np.any(length == b)
    x = x[length == 5*b]
    assert np.all((x[:, :6] @ inc + x[:, 6:10] +
                   (x[:, 10:11] if family == "pairs" else 0)) % b == 0)
    return x

# Normalize the last height to zero by subtracting an affine function
# vanishing on the four units/star edges. This subtracts one common
# residue from all six free heights and preserves their total parity.
def heights(b):
    h = digits(b)
    h = h[h.sum(axis=1) % 2 == 1]
    # Multiplication by an odd unit preserves all zero-height equations.
    j = np.argmax(h % 2, axis=1)
    return h[h[np.arange(len(h)), j] == 1].copy()

def caps(b, deficit):
    for lost in combinations_with_replacement(range(11), deficit):
        d = np.bincount(lost, minlength=11)
        if max(d) < b:
            yield lost, b-1-d

for family in ("pairs", "edges"):
    b = 8
    x, h = profiles(b, family), heights(b)
    rng = np.random.default_rng(20261204)
    rng.shuffle(x, axis=0)
    def missed(cap):
        live = h
        used = 0
        for row in x[np.all(x <= cap, axis=1)]:
            if not len(live):
                break
            live = live[(live @ row[:6]) % b != 0]
            used += 1
        return live, used
    live, used = missed(np.full(11, 5))
    print(family, "q=8 projected 40-profiles", len(x),
          "normalized odd height classes", len(h),
          "uncovered with every count <=5", len(live),
          "profiles examined", used, flush=True)
    tested = bad = 0
    for lost, cap in caps(8, 2):
        tested += 1
        if len(live):
            survivors, _ = missed(cap)
            if len(survivors):
                bad += len(survivors)
                if bad == len(survivors):
                    print("CANDIDATE", family, "q=8", cap.tolist(),
                          "six heights", survivors[0].tolist(), flush=True)
    print(family, "q=8 actual cap vectors", tested,
          "uncovered (cap,height class) pairs", bad, flush=True)

    # For q=4t, a base-4 profile lifts by multiplying all counts by t.
    # With c_i=q-1-d_i and sum(d)=q-6, the rounded base capacities
    # floor(c_i/t)=3-floor(d_i/t) have total deficit at most 3.
    b = 4
    x, h = profiles(b, family), heights(b)
    zeros = (x[:, :6] @ h.T) % b == 0
    masks = [int.from_bytes(row.tobytes(), "little")
             for row in np.packbits(zeros, axis=1, bitorder="little")]
    allbits = (1 << len(h))-1
    print(family, "base-4 projected 20-profiles", len(x),
          "normalized odd height classes", len(h), flush=True)
    for D in (1, 2, 3):
        nt = nb = misses = 0
        patterns = Counter()
        first = None
        for lost, cap in caps(4, D):
            nt += 1
            covered = 0
            for i in np.flatnonzero(np.all(x <= cap, axis=1)):
                covered |= masks[i]
                if covered == allbits:
                    break
            missing = allbits ^ covered
            if missing:
                nb += 1
                misses += missing.bit_count()
                patterns[tuple(sorted(Counter(lost).values(), reverse=True))] += 1
                if first is None:
                    j = (missing & -missing).bit_length()-1
                    first = (lost, h[j].tolist())
        print(family, "base-4 deficit", D, "caps", nt, "uncovered caps", nb,
              "uncovered cap/height pairs", misses, "patterns", dict(patterns),
              "first unresolved", first, flush=True)
```
