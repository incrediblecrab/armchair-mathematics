```python
import itertools as it
from collections import Counter
import numpy as np

I = np.arange(64)
P = np.arange(8)
rad = np.array([1, 4, 16])
C = (I[:, None] >> np.array([0, 2, 4])) & 3
Q = ((C[:, None, :] + C[None, :, :]) % 4) @ rad
negQ = ((-C) % 4) @ rad
H = np.arange(128)
A = Q[(H & 63)[:, None], (H & 63)[None, :]] + 64 * (
    (H >> 6)[:, None] ^ (H >> 6)[None, :])
neg = negQ[H & 63] + (H & 64)
bits = np.array([i.bit_count() for i in range(64)])
dot = (bits[I[:, None] & I[None, :]] & 1).astype(np.uint8)
proj = (C & 1) @ np.array([1, 2, 4])
E = (1, 4, 16)
perms = [tuple(C[:, p] @ rad) for p in it.permutations(range(3))]
length = C.sum(axis=1)
length2 = length[:, None] + length[None, :]
ways = np.array([1, 3, 3, 1])[C].prod(axis=1)
ways2 = ways[:, None] * ways[None, :]
reps = []
nbases = 0
for f in it.combinations(range(64), 3):
    i, j, k = (proj[v] for v in f)
    if len({0, i, j, k}) != 4 or i ^ j ^ k == 0:
        continue
    nbases += 1
    if all(f <= tuple(sorted(p[v] for v in f)) for p in perms):
        reps.append(f)
print("unordered F and representatives:", nbases, len(reps), flush=True)

def base_counts(f):
    # First index of length2 counts F terms, second counts E terms.
    fs = ((C @ C[list(f)]) % 4) @ rad
    b = np.zeros((19, 8, 64), dtype=np.int32)
    np.add.at(b, (length2, proj[:, None], Q[fs]), ways2)
    return b

pool = []
num_prefix = np.zeros(4, dtype=int)
num_old = 0
for f in reps:
    b = base_counts(f)
    local = []
    prefixes = [set() for _ in range(4)]
    for r in range(8):
        bad = np.zeros((4, 2, 64), dtype=bool)
        for p in range(8):
            bad[:, dot[r, p]] |= b[9:13, p] != 0
        ok9, ok10, ok11, ok12 = ~bad.reshape(4, 128)[:, neg]
        if not ok12[0]:
            continue
        prefixes[0].add(())
        zs = H[ok11]
        for a in zs:
            qa = int(a & 63)
            prefixes[1].add(qa)
            zs2 = zs[((zs & 63) >= qa) & ok10[A[a, zs]]]
            for z in zs2:
                qz = int(z & 63)
                prefixes[2].add((qa, qz))
                zs3 = zs2[((zs2 & 63) >= qz) & ok10[A[z, zs2]]
                          & ok9[A[A[a, z], zs2]]]
                for c in zs3:
                    prefixes[3].add((qa, qz, int(c & 63)))
                    local.append((r, (int(a), int(z), int(c))))
    num_prefix += [len(v) for v in prefixes]
    if local:
        pool.append((f, b, local))
        num_old += len(local)
print("projected prefixes at lengths 18..21:", num_prefix.tolist(),
      "normalized indexed old lifts:", num_old, flush=True)
assert (nbases, len(reps)) == (14336, 2456)
assert tuple(num_prefix) == (880, 5096, 4356, 736)

subset3 = ((P[:, None] >> np.arange(3)) & 1)
def ten_table(b, r, ex):
    # Rows are the six parity bits: F triples, then indexed extras.
    ex = np.array(ex)
    shift = ((subset3 @ C[ex & 63]) % 4) @ rad
    high = ((subset3 @ (ex >> 6)) % 2)[:, None] ^ dot[r, P][None, :]
    tab = np.zeros((8, 8, 2, 64), dtype=np.int32)
    tab[P[:, None], P[None, :], high] = b[
        (10 - bits[P])[:, None, None], P[None, :, None],
        Q[negQ[shift]][:, None, :]]
    return tab.reshape(64, 128)

def old_sequence(f, r, ex):
    return ([e for e in E for _ in range(3)] +
            [v + 64 * ((r >> i) & 1) for i, v in enumerate(f) for _ in range(3)]
            + list(ex))

def indexed_dp(seq):
    g = np.arange(256)
    d = np.zeros((13, 256), dtype=np.int64)
    d[0, 0] = 1
    for v in seq:
        pred = A[neg[v & 127], g & 127] + 128 * ((g >> 7) ^ (v >> 7))
        d[1:] += d[:-1, pred]
    return d

def certify(f, r, ex, h, x, y, u, v):
    old = old_sequence(f, r, ex)
    labels = ([0] * 9 + [(h >> i) & 1 for i in range(3) for _ in range(3)]
              + [(h >> i) & 1 for i in range(3, 6)])
    seq = [z + 128 * l for z, l in zip(old, labels)] + [x + 128*u, y + 128*v]
    d = indexed_dp(seq)
    print("G coordinates (new bit, old bit, q0, q1, q2):",
          [(z >> 7, (z >> 6) & 1, *map(int, C[z & 63])) for z in seq])
    print("length, indexed N12, sum of all indexed 12-buckets:",
          len(seq), int(d[12, 0]), int(d[12].sum()), flush=True)
    assert len(seq) == 23 and d[12, 0] == 0
    raise SystemExit

hist = Counter()
for f, b, local in pool:
    for r, ex in local:
        counts = ten_table(b, r, ex).sum(axis=0)
        assert counts.sum() == 352716
        hist[int(counts.min())] += 1
        holes = np.flatnonzero(counts == 0)
        if holes.size:
            a = int(holes[0])
            print("missing target in H:", (a >> 6, *map(int, C[a & 63])))
            certify(f, r, ex, 0, 0, int(neg[a]), 1, 1)
print("all old lifts have full ten-sum support; minimum indexed bucket-size histogram:",
      sorted(hist.items()), flush=True)

# For existence, new labels may be made constant in each designated triple:
# XOR the three cyclic rotations of a solution. Subtract a Q-homomorphism
# to make the three E labels zero. This leaves 64 old-label masks h.
# For each h, evaluate the bucket equations in parallel for all targets.
checked = 0
for f, b, local in pool:
    for r, ex in local:
        table = ten_table(b, r, ex)
        old = old_sequence(f, r, ex)
        total = 0
        for z in old:
            total = A[total, z]
        comp = A[total, neg]
        if checked == 0:
            dp = indexed_dp(old)
            assert dp[12, 0] == 0
            assert np.array_equal(dp[10, :128], table.sum(axis=0))
            assert np.array_equal(dp[11, :128], table.sum(axis=0)[comp])
        support = (table != 0).astype(np.uint8)
        ones = dot @ support
        fixed = (ones == 0) | (ones == support.sum(axis=0))
        val = ones != 0
        for h in range(64):
            # t=-x. The 11-bucket at t complements the 10-bucket at total-t.
            t = H[fixed[h, comp]]
            if not t.size:
                continue
            sums = A[t[:, None], t[None, :]]
            prv = val[h, comp[t]]
            good = fixed[h, sums] & (val[h, sums] ^ prv[:, None] ^ prv[None, :])
            if good.any():
                i, j = np.argwhere(good)[0]
                u = 1 ^ int(prv[i]) ^ (int(h).bit_count() & 1)
                v = 1 ^ int(prv[j]) ^ (int(h).bit_count() & 1)
                certify(f, r, ex, h, int(neg[t[i]]), int(neg[t[j]]), u, v)
        checked += 1
print("old lifts exhausted:", checked, "unordered extension pairs per lift:", 8256,
      "total lift/pair systems:", checked * 8256, "consistent systems:", 0)
```
