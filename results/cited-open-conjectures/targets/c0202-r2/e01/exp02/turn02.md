```python
import numpy as np
from collections import Counter

U = np.uint64
roots = ("001", "00001", "00111", "01101")  # All distinct roots from turn 1.

def gray(t):
    return t ^ (t >> 1)

def rank(w):
    for k in (1, 2, 4, 8, 16, 32):
        w = w ^ (w >> k)
    return w

def rotations(w, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield w
        w = ((w << 1) & mask) | (w >> (n - 1))

def C(w, n):
    return min(rank(v) for v in rotations(w, n))

def canonical_ranks(t, n):
    r = np.asarray(t, dtype=U)
    best = r.copy()
    mask = U((1 << n) - 1)
    last = r & U(1)
    for _ in range(n - 1):
        r = (((r << U(1)) & mask) ^ last
             ^ ((r >> U(n - 1)) * (mask ^ U(1))))
        np.minimum(best, r, out=best)
    return best

def first_occurrences(t, n):
    # Independent interval check: rotate actual Gray words and invert each
    # rotation, discarding a rank only on exhibiting a strictly earlier one.
    w = gray(t)
    mask = U((1 << n) - 1)
    for _ in range(n - 1):
        w = ((w << U(1)) & mask) | (w >> U(n - 1))
        keep = rank(w) >= t
        if not keep.all():
            t, w = t[keep], w[keep]
            if not len(t):
                break
    return t

for n, expected in ((53, 704), (59, 788), (61, 1050)):
    mask = (1 << n) - 1
    constants = {0, rank(mask)}
    base = set()
    for u in roots:
        p = len(u)
        for q in range(1, (n + 2) // p + 1):
            d = n - p*q
            if abs(d) not in (1, 2):
                continue
            s = u*q
            for j in range(p):
                v = s[j:] + s[:j]
                if d > 0:
                    edited = [format(k, f"0{d}b") + v for k in range(1 << d)]
                else:
                    edited = [v[-d:]]
                base.update(C(int(w, 2), n) for w in edited)
    base -= constants
    flips = np.array([(1 << k) - 1 for k in range(n, 0, -1)], dtype=U)
    pool = base | set(map(int, canonical_ranks(
        np.array(sorted(base), dtype=U)[:, None] ^ flips, n).ravel()))
    R = np.array(sorted(pool - constants), dtype=U)
    assert len(R) == expected
    V = canonical_ranks(R[:, None] ^ flips, n)
    H = np.min(np.where((V > R[:, None]) & (V != U(rank(mask))),
                        V, U(1 << n)), axis=1)
    assert np.all(H < U(1 << n))
    endpoints = np.unique(np.concatenate((R, H)))
    assert np.array_equal(first_occurrences(endpoints, n), endpoints)

    distances = Counter()
    neighbor_is_successor = 0
    skipped = 0
    widest = (0, 0, 0)
    example = C(int(("001" * ((n + 1) // 3))[:-1], 2), n) if n % 3 == 2 else None
    for a, h in zip(map(int, R), map(int, H)):
        b = h
        for lo in range(a + 1, h, 32768):
            candidates = U(lo) + np.arange(min(h - lo, 32768), dtype=U)
            fixed = first_occurrences(candidates, n)
            if len(fixed):
                b = int(fixed[0])
                break
        x, y = gray(a), gray(b)
        direct = (x ^ y).bit_count()
        dist = min((x ^ v).bit_count() for v in rotations(y, n))
        distances[(direct, dist)] += 1
        neighbor_is_successor += (b == h)
        skipped += b - a - 1
        widest = max(widest, (b - a, a, b))
        if a == example:
            print("delete final 1 of (001)^q:", n, "q", (n + 1)//3,
                  "first ranks", a, b, "flips MSB-first",
                  [i for i in range(1, n+1) if ((x ^ y) >> (n-i)) & 1])
        if b < h:
            vals = [C(x ^ (1 << k), n) for k in reversed(range(n))]
            assert C(x, n) == a and C(y, n) == b and dist > 1
            assert not any(a < v <= b for v in vals if v not in constants)
            print("CERTIFICATE:", n, format(x, f"0{n}b"), a,
                  format(y, f"0{n}b"), b, vals)
    print("n", n, "true successors checked", len(R),
          "earliest later neighbor is true successor", neighbor_is_successor,
          "(first-word distance, necklace distance):counts", dict(distances),
          "interior ranks excluded", skipped,
          "largest (rank difference, predecessor rank, successor rank)", widest)
```
