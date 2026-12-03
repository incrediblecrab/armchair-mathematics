```python
from collections import Counter
import numpy as np

Q = 1_000_000_007
FIRST, LAST = 8193, 8320

def cosets(p):
    H = {pow(x, 32, p) for x in range(1, p)}
    unused = set(range(1, p))
    classes = []
    while unused:
        a = min(unused)
        C = sorted(a * x % p for x in H)
        assert set(C) <= unused
        classes.append(C)
        unused.difference_update(C)
    assert len(classes) == 32 and 32 * len(H) == p - 1
    return np.array(classes, dtype=np.int64)

def half_sums(columns):
    sums = np.empty((1 << len(columns), 4), dtype=np.int64)
    sums[0] = 0
    for bit, v in enumerate(columns):
        k = 1 << bit
        np.add(sums[:k], v, out=sums[k:2*k])
    sums %= Q
    return sums

def signed_row(N):
    c = 1
    for j in range(N + 1):
        yield c
        c = -c * (N - j) // (j + 1)

for p in (97, 353):
    C = cosets(p)
    indices = (C[:, None, :] - np.arange(4)[None, :, None]) % p
    B = np.zeros(p, dtype=np.int64)
    B[0] = 1
    for _ in range(FIRST - 3):
        B = (B - np.roll(B, 1)) % Q

    hist = Counter()
    exact_hits = 0
    for n in range(FIRST, LAST + 1):
        N = n - 3
        if n in (FIRST, LAST):
            folded = [0] * p
            for j, c in enumerate(signed_row(N)):
                folded[j % p] += c
            assert B.tolist() == [v % Q for v in folded]

        V = B[indices].sum(axis=2) % Q
        if n == FIRST:
            print("p, n, coset of 1, four residues:",
                  p, n, C[0].tolist(), V[0].tolist(), flush=True)

        L = half_sums(V[:16])
        T = (-half_sums(V[16:])) % Q
        # The first two residues pack injectively, below Q**2 < 2**63.
        keys = L[:, 0] * Q + L[:, 1]
        targets = T[:, 0] * Q + T[:, 1]
        order = np.argsort(keys)
        keys = keys[order]
        lo = np.searchsorted(keys, targets, side="left")
        hi = np.searchsorted(keys, targets, side="right")

        count2 = int((hi - lo).sum())
        count3 = 0
        matches = []
        for r in np.flatnonzero(lo < hi):
            left = order[lo[r]:hi[r]]
            left = left[L[left, 2] == T[r, 2]]
            count3 += len(left)
            for l in left[L[left, 3] == T[r, 3]]:
                matches.append(int(l) | (int(r) << 16))

        assert matches.count(0) == 1
        matches.remove(0)
        hist[count2 - 1, count3 - 1, len(matches)] += 1
        if matches:
            row = list(signed_row(N))
            for mask in matches:
                selected = [i for i in range(32) if mask >> i & 1]
                period = [0] * p
                for a in C[selected].ravel():
                    period[int(a)] = 1
                S = tuple(sum(c for j, c in enumerate(row) if period[(j+h) % p])
                          for h in range(4))
                assert all(s % Q == 0 for s in S)
                reps = C[selected, 0].tolist()
                if not any(S):
                    exact_hits += 1
                    print("EXACT HIT: n, p, coset representatives, four integer sums:",
                          n, p, reps, S, flush=True)
                else:
                    print("Rejected modular match: n, p, representatives, nonzero windows:",
                          n, p, reps, [h for h, s in enumerate(S) if s], flush=True)

        B = (B - np.roll(B, 1)) % Q

    assert sum(hist.values()) == LAST - FIRST + 1
    print("p =", p, "; histogram {(nonempty 2-, 3-, 4-window modular matches): number of n}:",
          dict(sorted(hist.items())), "; exact hits:", exact_hits, flush=True)
```
