```python
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import numpy as np

g = sum(1 << j for j in (11, 9, 7, 6, 5, 1, 0))
s = []
x = 1
for i in range(23):
    s.append(x)
    x <<= 1
    if x & (1 << 11):
        x ^= g
assert x == 1 and s[:11] == [1 << i for i in range(11)]

def span(basis):
    a = [0]
    for b in basis:
        a += [w ^ b for w in a]
    return a

def dot(a, b):
    return (a & b).bit_count() & 1

# Verify that index shifts and doubling act by linear automorphisms
# on the original syndrome columns before using them to reduce triples.
for perm in ([(i + 1) % 23 for i in range(23)], [2*i % 23 for i in range(23)]):
    linear = span([s[perm[i]] for i in range(11)])
    assert len(set(linear)) == 2048
    assert all(linear[s[i]] == s[perm[i]] for i in range(23))

remaining = set(combinations(range(23), 3))
reps = []
while remaining:
    abc = min(remaining)
    orb = {tuple(sorted((pow(2, j, 23)*i + d) % 23 for i in abc))
           for j in range(11) for d in range(23)}
    assert orb <= remaining
    remaining -= orb
    reps.append((abc, len(orb)))
print("Triple representatives and orbit sizes:", reps)

original = span([g << j for j in range(12)])
assert min(w.bit_count() for w in original if w) == 7
assert all(reduce(xor, (s[i] for i in range(23) if w >> i & 1), 0) == 0
           for w in original)

pc = np.array([i.bit_count() for i in range(4096)], dtype=np.int16)
evaluations = {f: sum(dot(f, col) << i for i, col in enumerate(s))
               for f in range(1, 2048)}

def verify_minimizer(f, t, E, normals, expected):
    # Recover an actual high-bit mask h from its character t on E.
    piv = {}
    for j, b in enumerate(E):
        rhs = (t >> j) & 1
        while b:
            p = b.bit_length() - 1
            if p not in piv:
                piv[p] = (b, rhs)
                break
            v, r = piv[p]
            b, rhs = b ^ v, rhs ^ r
        assert b
    h = 0
    for p, (v, r) in sorted(piv.items()):
        h |= (r ^ dot(v, h)) << p
    assert all(dot(b, h) == (t >> j & 1) for j, b in enumerate(E))

    coords, used = [f], {0, f}
    for v in normals:
        if v not in used:
            coords.append(v)
            used |= {u ^ v for u in used}
    assert len(coords) == 9
    terms = []
    for i, col in enumerate(s):
        u = sum(dot(b, col) << j for j, b in enumerate(coords[1:]))
        terms.append(4*u + 2*(h >> i & 1) + dot(f, col))

    # Group encoding: 4*u+r, u an 8-bit XOR coordinate, r modulo 4.
    dp = np.zeros((13, 1024), dtype=np.int64)
    dp[0, 0] = 1
    idx = np.arange(1024)
    for i, z in enumerate(terms):
        dest = ((idx ^ z) & ~3) | ((idx + z) & 3)
        for k in range(min(i+1, 12), 0, -1):
            dp[k, dest] += dp[k-1]
    assert int(dp[12, 0]) == expected
    return h, terms, int(dp[12, 0])

total = np.zeros(8193, dtype=np.int64)
best = None
for (a, b, c), mult in reps:
    ab, bc = (1 << a) ^ (1 << b), (1 << b) ^ (1 << c)
    # First 13 generators span the even kernel; the final g is odd.
    E = [g ^ (g << j) for j in range(1, 12)] + [ab, bc]
    K = span(E + [g])
    assert len(set(K)) == 16384 and not any(w.bit_count() == 4 for w in K)
    I = np.array([i for i, w in enumerate(K) if w.bit_count() == 12])
    assert I.max() < 8192
    W = np.array(K, dtype=np.int32)[I]
    m = len(W)
    F = [f for f, v in evaluations.items() if not (dot(ab, v) or dot(bc, v))]
    assert len(F) == 511

    hist = np.zeros(8193, dtype=np.int64)
    fmins = Counter()
    witness = None
    for start in range(0, len(F), 32):
        fs = F[start:start+32]
        masks = np.array([evaluations[f] for f in fs], dtype=np.int32)
        overlap = masks[:, None] & W
        ones = pc[overlap & 4095] + pc[overlap >> 12]
        assert not np.any(ones & 1)
        A = np.zeros((len(fs), 8192), dtype=np.int16)
        A[:, I] = 1 - 2*((ones // 2) & 1)

        # Walsh transform: entry t sums (-1)^(carry + h.w).
        # Each t represents exactly 2^(23-13) actual high-bit lifts.
        d = 1
        while d < 8192:
            B = A.reshape(len(fs), -1, 2*d)
            left, right = B[:, :, :d].copy(), B[:, :, d:]
            B[:, :, :d] = left + right
            right[:] = left - right
            d *= 2
        assert not np.any((m + A) & 1)
        N = (m + A) // 2
        hist += np.bincount(N.ravel(), minlength=8193)
        fmins.update(map(int, N.min(axis=1)))
        j, t = np.unravel_index(int(N.argmin()), N.shape)
        item = (int(N[j, t]), fs[j], int(t))
        if witness is None or item < witness:
            witness = item

    assert hist.sum() == 511 * 8192
    lo, hi = map(int, np.flatnonzero(hist)[[0, -1]])
    n, f, t = witness
    assert n == lo
    h, terms, dp_count = verify_minimizer(f, t, E, F, n)
    print("triple", (a,b,c), "projected 12-masks", m, "N12 range", (lo,hi),
          "per-functional minima", sorted(fmins.items()), "indexed DP", dp_count)
    total += hist * (mult * 1024)
    if best is None or lo < best[0]:
        best = (lo, (a,b,c), f, h, terms)

assert int(total.sum()) == 1771 * 511 * (1 << 23)
lo, hi = map(int, np.flatnonzero(total)[[0, -1]])
print("Labelled (triple,f,h) choices:", int(total.sum()), "with N12=0:", int(total[0]))
print("Exact global N12 range:", (lo,hi), "choices attaining minimum:", int(total[lo]))
print("DP-verified minimizer (N12,triple,f,h,terms encoded as 4*u+r):", best)
```
