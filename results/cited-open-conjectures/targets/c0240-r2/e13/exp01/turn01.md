```python
from itertools import combinations
from math import comb, gcd
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
units = [u for u in range(35) if gcd(u, 35) == 1]
inv = {u: pow(u, -1, 35) for u in units}
seeds = [
    (a, d)
    for a, ds in [
        ("27521", "44471 46471 41111 40571 66751 43411 13731 11531 55301 41211 75001 07241 07051 62510 51501 21061 23331 05741 66261 66461 70351 47271 64361 15141 07541 62210 72361 23741 23241 55141 45111 33121"),
        ("42471", "41511 76651 64171"),
        ("55201", "41111 50761 35021 47111 41311 52661 23621 23721 42471"),
        ("70151", "45211"),
        ("41111", "64751"),
    ]
    for d in ds.split()
]
assert len(seeds) == 46

# Normalize an ordered pair at unit distance to (0,1). The only seven-set
# orbit without such a pair consists of the five cosets of 5Z/35.
seen, reps, sizes = set(), [], []
for extra in combinations(range(2, 35), 5):
    B = (0, 1) + extra
    mask = 3 + sum(1 << x for x in extra)
    if mask in seen:
        continue
    stab = 0
    for x in B:
        for y in B:
            u = inv.get((y-x) % 35)
            if u is not None:
                image = sum(1 << ((u*(z-x)) % 35) for z in B)
                seen.add(image)
                stab += image == mask
    assert stab and 840 % stab == 0
    reps.append(B)
    sizes.append(840 // stab)
assert len(seen) == comb(33, 5)
del seen
reps.append(tuple(range(0, 35, 5)))
sizes.append(5)
assert sum(sizes) == comb(35, 7)
print("Affine classes, labeled sets:", len(reps), sum(sizes), flush=True)

R = np.array(reps, dtype=np.uint8)
sizes = np.array(sizes, dtype=np.int64)
# Witness: one-based seed number, unit, first period mask, second mask (0 for one row).
W = np.zeros((len(R), 4), dtype=np.uint8)

def subset_xors(cols):
    out = np.empty(cols.shape[:-1] + (1 << cols.shape[-1],), dtype=cols.dtype)
    out[..., 0] = 0
    for j in range(cols.shape[-1]):
        k = 1 << j
        np.bitwise_xor(out[..., :k], cols[..., j, None], out=out[..., k:2*k])
    return out

def scale(x, k):
    for _ in range(k):
        x = (x << 1) ^ (11 if x & 4 else 0)
    return x

mul = np.array([[scale(x, k) for k in range(7)] for x in range(8)], dtype=np.uint8)
bank = []
for s, (a, d) in enumerate(seeds, 1):
    a, d = (np.array(list(map(int, v))) for v in (a, d))
    for u in units:
        w = (u*np.arange(35)) % 35
        j, k = w % 5, w // 5
        bank.append((s, u, mul[a[j], k] | (mul[d[j], (3*k) % 7] << 3)))

t5 = np.arange(5, dtype=np.uint8)
t35 = np.arange(35, dtype=np.uint8)
pos5 = (R[:, None, :] + t5[None, :, None]) % 35
resxor = subset_xors(np.uint8(1) << (R % 5))
rotate = np.array([[
    ((p << t) | (p >> (5-t))) & 31 for p in range(32)
] for t in range(5)], dtype=np.uint8)
solutions = np.array([
    sum(1 << h for h in range(32) if (p & h).bit_count() % 2)
    for p in range(32)
], dtype=np.uint32)

for s, u, cols in bank:
    active = np.flatnonzero(W[:, 0] == 0)
    if not len(active):
        break
    zero = subset_xors(cols[pos5[active]])[..., 1:] == 0
    eligible = np.flatnonzero((np.count_nonzero(zero, axis=2) == 1).all(axis=1))
    if not len(eligible):
        continue
    lam = 1 + np.argmax(zero[eligible], axis=2)
    ids = active[eligible]
    p = rotate[t5, resxor[ids[:, None], lam]]
    choices = np.bitwise_and.reduce(solutions[p], axis=1)
    hit = choices != 0
    ids = ids[hit]
    if not len(ids):
        continue
    hs = np.array([(m & -m).bit_length()-1 for m in map(int, choices[hit])],
                  dtype=np.uint8)
    W[ids, 0], W[ids, 1], W[ids, 2] = s, u, hs

    # Independent acceptance check: literally obtain 0,...,127 on every translate.
    for lo in range(0, len(ids), 128):
        ii = ids[lo:lo+128]
        pos = (R[ii, None, :] + t35[None, :, None]) % 35
        ext = cols[pos] | ((((hs[lo:lo+128, None, None] >> (pos % 5)) & 1)) << 6)
        vals = subset_xors(ext)
        vals.sort(axis=-1)
        assert np.all(vals == np.arange(128, dtype=np.uint8))

single = np.flatnonzero(W[:, 0] != 0)
survivors = np.flatnonzero(W[:, 0] == 0)
print("One row: classes, labeled sets, 35-translate checks, remaining:",
      len(single), int(sizes[single].sum()), 35*len(single), len(survivors))
print("One-row first hits by seed:", np.bincount(W[single, 0], minlength=47)[1:].tolist())
if len(single):
    i = max(map(int, single), key=lambda i: (int(W[i, 0]), int(W[i, 1]), -i))
    s, u, h, _ = map(int, W[i])
    cols = bank[(s-1)*len(units) + units.index(u)][2]
    lam = 1 + np.argmax(subset_xors(cols[pos5[i]])[:, 1:] == 0, axis=1)
    print("One-row example: B, seed, u, h, dependency masks, residue parities:",
          reps[i], seeds[s-1], u, h, lam.tolist(), rotate[t5, resxor[i, lam]].tolist())
print("One-row stage seconds:", round(monotonic()-start, 2), flush=True)

planes = [(a, b, a ^ b) for a in range(1, 32) for b in range(a+1, 32) if b < (a ^ b)]
assert len(planes) == 155
period = np.array([
    sum(((h >> (i % 5)) & 1) << i for i in range(35)) for h in range(32)
], dtype=np.uint64)

def plane_witness(words, masks):
    # words[r,q] is the actual 35-bit word for periodic mask r and base coefficient q.
    d0 = ((words[0, :, None] & masks) == 0).any(axis=1)
    d0[0] = False
    x0 = np.flatnonzero(d0)
    if d0[np.bitwise_xor.outer(x0, x0)].any():
        return None  # The same additive triple belongs to every plane.
    D = ((words[:, :, None] & masks) == 0).any(axis=2)
    D[0, 0] = False
    X = [np.flatnonzero(row) for row in D]
    admissible = [not D[r, np.bitwise_xor.outer(x0, X[r])].any() for r in range(32)]
    for h, k, hk in planes:
        if not (admissible[h] and admissible[k] and admissible[hk]):
            continue
        if D[hk, np.bitwise_xor.outer(X[h], X[k])].any():
            continue
        # Independently build D in the actual 8-bit coefficient coordinates.
        cw = words[[0, h, k, hk]].ravel()
        assert len(np.unique(cw)) == 256
        vanishes = (cw[:, None] & masks) == 0
        assert np.all(vanishes.sum(axis=0) == 2)
        direct = vanishes.any(axis=1)
        direct[0] = False
        xs = np.flatnonzero(direct)
        assert not direct[np.bitwise_xor.outer(xs, xs)].any()
        return h, k, xs.tolist()
    return None

failed, unfinished, two_example = [], [], None
if len(survivors):
    wordbank = []
    for s, u, cols in bank:
        rows = np.array([
            sum(((int(c) >> j) & 1) << i for i, c in enumerate(cols))
            for j in range(6)
        ], dtype=np.uint64)
        words = period[:, None] ^ subset_xors(rows)[None, :]
        assert len(np.unique(words)) == 2048
        wordbank.append((s, u, words))
    for si, i in enumerate(map(int, survivors)):
        Bmask = sum(1 << z for z in reps[i])
        masks = np.array([
            ((Bmask << t) | (Bmask >> (35-t))) & ((1 << 35)-1)
            for t in range(35)
        ], dtype=np.uint64)
        for bi, (s, u, words) in enumerate(wordbank):
            if bi % 24 == 0 and monotonic()-start > 268:
                unfinished = survivors[si:].tolist()
                print("Budget stop at representative index, next seed/unit:", i, s, u)
                break
            result = plane_witness(words, masks)
            if result is not None:
                h, k, xs = result
                W[i] = s, u, h, k
                if two_example is None:
                    two_example = reps[i], seeds[s-1], u, h, k, xs
                break
        else:
            failed.append(i)
        if unfinished:
            break

two = np.flatnonzero(W[:, 3] != 0)
print("Two rows: classes, labeled sets:", len(two), int(sizes[two].sum()))
if two_example is not None:
    print("Two-row example: B, seed, u, h, k, complete D:", two_example)
print("Bank exhausted without certificate:", len(failed), "not exhausted:", len(unfinished))
for label, ids in (("Exhausted", failed), ("Unfinished", unfinished)):
    if len(ids) <= 50:
        print(label, [reps[i] for i in ids])
    else:
        import base64, zlib
        print(label, "seven uint8 positions per row, zlib+base85:",
              base64.b85encode(zlib.compress(R[ids].tobytes())).decode())
print("Certified total: classes, labeled sets:", len(single)+len(two),
      int(sizes[W[:, 0] != 0].sum()))
print("SHA256 of ordered uint8 (B[0:7],seed,u,h,k) records:",
      sha256(np.column_stack((R, W)).tobytes()).hexdigest())
```
