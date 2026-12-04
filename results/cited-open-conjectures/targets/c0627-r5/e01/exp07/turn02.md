```python
import numpy as np
from itertools import product
from math import comb

# Exhaust all rank-11 supports. Coordinates 4,5 (zero-based) separate
# two halves. Each half enforces zero off the separator and records every
# attainable (separator sum, selected length), using no low terms.
r, d, n, target = 11, 10, 24, 44
patterns = (1, 3, 5, 7)

def half(extras):
    pool = []
    H = np.zeros((4, 4, 1), dtype=np.uint64)
    H[0, 0, 0] = 1  # bit ell denotes an attainable selected length ell
    for i in range(4):
        M = H.shape[2]
        K = np.zeros((4, 4, 16*M), dtype=np.uint64)
        for mask in range(16):
            ps = [p for j, p in enumerate(patterns) if mask >> j & 1]
            moves = set()
            for xs in product(range(4), repeat=len(ps)):
                ell = sum(xs)
                h = sum(x for p, x in zip(ps, xs) if p & 2) % 4
                c = sum(x for p, x in zip(ps, xs) if p & 4) % 4
                moves.add((ell, h, c))
            block = K[:, :, mask*M:(mask+1)*M]
            for ell, h, c in moves:
                for b in range(4):
                    block[(b+h)%4, c] |= H[(-ell)%4, b] << ell
        pool.extend(p << i for p in patterns)
        H = K
    for p in extras:
        K = H.copy()
        for x in (1, 2, 3):
            K |= np.roll(H, (x*(p&1), x*((p>>1)&1)), axis=(0, 1)) << x
        H = np.concatenate((H, K), axis=2)
        pool.append(p << 4)
    assert 3*len(pool) < 64 and H.shape[2] == 1 << len(pool)
    return pool, H

def reflect(v):
    return int(f"{v:010b}"[::-1], 2)

LP, L = half([1])
RP, R = half([1, 3])
RP = [reflect(v) for v in RP]
full = {p << i for i in range(d) for p in patterns if p << i < 1 << d}
assert len(full) == 35 and set(LP).isdisjoint(RP) and set(LP+RP) == full
lcards = np.fromiter((i.bit_count() for i in range(1 << len(LP))), np.uint8)
rcards = np.fromiter((i.bit_count() for i in range(1 << len(RP))), np.uint8)
tested = failures = 0
examples = []
for k in range(n-len(RP), len(LP)+1):
    li, ri = np.flatnonzero(lcards == k), np.flatnonzero(rcards == n-k)
    lrows = L.reshape(16, -1)[:, li].T
    profiles, first, freq = np.unique(lrows, axis=0, return_index=True, return_counts=True)
    # Each entry's bitset names exactly those right supports that can
    # complete a particular (left separator sum, left length) to (0,44).
    tests = []
    for a, b in product(range(4), repeat=2):
        rights = R[(-b)%4, (-a)%4, ri]  # reflection swaps the separator coordinates
        for ell in range(max(0, target-3*(n-k)), min(target, 3*k)+1):
            flags = np.asarray((rights >> (target-ell)) & 1, dtype=np.uint8)
            ids = int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")
            if ids:
                tests.append((ids.bit_count(), 4*a+b, 1 << ell, ids))
    tests.sort(key=lambda t: -t[0])
    all_right = (1 << len(ri))-1
    bad = 0
    for row, ix, copies in zip(profiles, first, freq):
        row = tuple(map(int, row))
        covered = 0
        for _, s, bit, ids in tests:
            if row[s] & bit:
                covered |= ids
                if covered == all_right:
                    break
        if covered != all_right:
            missing = all_right ^ covered
            bad += int(copies)*missing.bit_count()
            if len(examples) < 8:
                lm = int(li[ix])
                rm = int(ri[(missing & -missing).bit_length()-1])
                examples.append(sorted([v for j, v in enumerate(LP) if lm >> j & 1] +
                                       [v for j, v in enumerate(RP) if rm >> j & 1]))
    total = len(li)*len(ri)
    tested += total
    failures += bad
    print("left types", k, "pairs", total, "without high-only 44-zero", bad, flush=True)
assert tested == comb(35, 24)
print("EXHAUSTIVE", tested, "high-only failures", failures, "example failures", examples)
```
