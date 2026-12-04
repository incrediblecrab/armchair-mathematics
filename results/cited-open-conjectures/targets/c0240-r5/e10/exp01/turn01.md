```python
import math
import tempfile
import time
from pathlib import Path

import numpy as np

start = time.monotonic()
N, FULL, SCALE = 35, (1 << 35) - 1, 1 << 17
shifts = (1, 5, 7)
units = [a for a in range(1, N) if math.gcd(a, N) == 1]
work = Path(tempfile.mkdtemp(prefix="translate35-"))

if hasattr(np, "bitwise_count"):
    pop = np.bitwise_count
else:
    lut = np.array([i.bit_count() for i in range(4096)], dtype=np.uint8)
    def pop(x):
        return lut[x & 4095] + lut[(x >> 12) & 4095] + lut[x >> 24]

def rot(x, j):
    return ((x << j) & FULL) | (x >> (N - j))

def minrot(x):
    y = x.copy()
    for j in range(1, N):
        np.minimum(y, rot(x, j), out=y)
    return y

def period(x):
    return np.where(rot(x, 5) == x, 5, np.where(rot(x, 7) == x, 7, 35))

def edge_necklaces(w):
    # The least rotation begins at a set bit following a longest cyclic gap.
    # Hence it has bit 0 set and no bit above 35-ceil(35/w).
    top = N - (N + w - 1) // w
    lo = top // 2
    a = np.arange(1 << lo, dtype=np.uint64)
    b = np.arange(1 << (top - lo), dtype=np.uint64)
    ca, cb = pop(a), pop(b)
    for i in range(w):
        A = (a[ca == i] << 1) | 1
        B = b[cb == w - 1 - i] << (lo + 1)
        if not len(A) or not len(B):
            continue
        chunk = max(1, 32768 // len(A))
        for j in range(0, len(B), chunk):
            e = (A[None, :] | B[j:j+chunk, None]).ravel()
            for s in range(1, N):
                e = e[e <= rot(e, s)]
                if not len(e):
                    break
            if len(e):
                yield e

toggles = {}
for t in shifts:
    cycles = [sum(1 << x for x in range(i, N, t)) for i in range(t)]
    toggles[t] = np.array([
        sum(cycles[i] for i in range(t) if (v >> i) & 1)
        for v in range(1 << t)
    ], dtype=np.uint64)

weight = np.array([0] + [SCALE >> i for i in range(1, 18)], dtype=np.int32)

def mean_survives(b):
    # Opposite shifts have equal differences. Divide out the stabilizer
    # to count distinct translates, excluding every copy of B itself.
    h = np.zeros(len(b), dtype=np.int32)
    stab = np.ones(len(b), dtype=np.int32)
    nb = ~b
    for s in range(1, 18):
        d = pop(rot(b, s) & nb)
        h += weight[d]
        stab += 2 * (d == 0)
    return 3 * h > SCALE * stab

raw = np.zeros((3, 6), dtype=np.int64)
audit = np.zeros((3, 6, 18), dtype=np.int64)
found = []
for d in range(1, 6):
    for e in edge_necklaces(2*d):
        p = period(e)
        for ti, t in enumerate(shifts):
            # E[x] = B[x] xor B[x-t]. Prefix XOR inverts it on each
            # cycle iff the final parity on every cycle is zero.
            x = e.copy()
            s = t
            while s < N:
                x ^= (x << s) & FULL
                s *= 2
            good = (x >> (N-t)) == 0
            if not np.any(good):
                continue
            b = (x[good, None] ^ toggles[t][None, :]).ravel()
            mult = np.repeat(p[good], 1 << t)
            assert np.array_equal(b ^ rot(b, t), np.repeat(e[good], 1 << t))
            raw[ti, d] += mult.sum(dtype=np.int64)
            k = pop(b)
            small = k <= 17
            b, k, mult = b[small], k[small], mult[small]
            hit = mean_survives(b)
            if np.any(hit):
                np.add.at(audit[ti, d], k[hit], mult[hit])
                found.append(minrot(b[hit]))

    for ti, t in enumerate(shifts):
        ell = N // t
        coeff = [1] + [0] * (2*d)
        for _ in range(t):
            coeff = [
                sum(2 * math.comb(ell, h) * coeff[j-h]
                    for h in range(0, min(ell, j)+1, 2))
                for j in range(2*d+1)
            ]
        assert int(raw[ti, d]) == coeff[2*d], (t, d, raw[ti, d], coeff)
    print("audited changes", 2*d, "raw counts for shifts 1,5,7:",
          raw[:, d].tolist(), flush=True)

seeds = np.unique(np.concatenate(found))
del found
print("distinct surviving necklaces seen at normalized shifts:", len(seeds), flush=True)

tables = {
    a: np.array([
        [sum(1 << ((a*(7*j+i)) % N) for i in range(7) if (v >> i) & 1)
         for v in range(128)]
        for j in range(5)
    ], dtype=np.uint64)
    for a in units
}

def image(x, a):
    tab = tables[a]
    y = tab[0, x & 127]
    for j in range(1, 5):
        y |= tab[j, (x >> (7*j)) & 127]
    return minrot(y)

blocks = []
for j in range(0, len(seeds), 8192):
    x = seeds[j:j+8192]
    best = x.copy()
    for a in units[1:]:
        np.minimum(best, image(x, a), out=best)
    blocks.append(np.unique(best))
reps = np.unique(np.concatenate(blocks))
k = pop(reps)
p = period(reps)

# Independent H calculation: shifts 0,...,period-1 give distinct translates.
hnum = np.zeros(len(reps), dtype=np.int32)
for s in range(1, N):
    hnum += (s < p) * weight[pop(rot(reps, s) & ~reps)]
assert np.all(3*hnum > 2*SCALE)

# Re-expand each affine orbit. Reproduce the enumeration's labelled
# survivor counts separately at every size, shift type, and change count.
imgs = np.sort(np.stack([image(reps, a) for a in units]), axis=0)
assert np.array_equal(imgs[0], reps)
orbit = np.zeros(len(reps), dtype=np.int64)
again = np.zeros_like(audit)
for i, v in enumerate(imgs):
    fresh = np.ones(len(v), dtype=bool) if not i else v != imgs[i-1]
    orbit += fresh * p
    for ti, t in enumerate(shifts):
        d = pop(v ^ rot(v, t)) // 2
        ok = fresh & (d > 0) & (d <= 5)
        np.add.at(again[ti], (d[ok], k[ok]), p[ok])
assert np.array_equal(again, audit)

# Burnside gives an independent denominator: all affine classes by size.
burn = [0]*18
for a in units:
    for s in range(N):
        seen = set()
        c = [1] + [0]*17
        for v in range(N):
            if v in seen:
                continue
            j, ell = v, 0
            while j not in seen:
                seen.add(j)
                ell += 1
                j = (a*j+s) % N
            for z in range(17, ell-1, -1):
                c[z] += c[z-ell]
        burn = [x+y for x, y in zip(burn, c)]
assert all(x % (35*24) == 0 for x in burn)

out = work / "survivors.npz"
np.savez_compressed(out, B=reps, k=k, H_num=hnum, H_den=SCALE,
                    orbit=orbit, raw=raw, audit=audit)
print("k : all affine classes, 3H>2 classes, labelled 3H>2 masks")
for z in range(18):
    sel = k == z
    print(z, burn[z]//840, int(sel.sum()), int(orbit[sel].sum()))
print("total surviving affine/complement classes:", len(reps))
print("saved:", out, "seconds:", round(time.monotonic()-start, 1))
```
