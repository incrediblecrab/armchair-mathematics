```python
from itertools import combinations
from math import gcd, comb
from collections import Counter
import hashlib
import numpy as np

U = [u for u in range(35) if gcd(u, 35) == 1]
seen, reps, weights = set(), [], []
for tail in combinations(range(1, 35), 5):
    B = (0,) + tail
    if B in seen:
        continue
    orbit = {tuple(sorted(u*(x-b) % 35 for x in B)) for b in B for u in U}
    assert min(orbit) == B and len(orbit)*35 % 6 == 0
    reps.append(B)
    weights.append(len(orbit)*35//6)
    seen.update(orbit)
assert len(seen) == comb(34, 5) and sum(weights) == comb(35, 6)
del seen
print("affine classes, labeled six-sets:", len(reps), sum(weights), flush=True)

# F8 in the polynomial basis, beta^3 = beta+1.
pw = [1, 2, 4, 3, 6, 7, 5]
M = np.zeros((8, 8), dtype=np.uint8)
for i in range(7):
    for j in range(7):
        M[pw[i], pw[j]] = pw[(i+j) % 7]
inv = np.array([0] + [int(np.flatnonzero(M[x] == 1)[0]) for x in range(1, 8)])
nums = np.arange(8**5, dtype=np.int32)
sh = 3*np.arange(5, dtype=np.int32)
digits = ((nums[:, None] >> sh) & 7).astype(np.uint8)
leading = np.zeros(len(nums), dtype=np.uint8)
for j in range(5):
    leading = np.where(digits[:, j] != 0, digits[:, j], leading)
norm = (M[inv[leading, None], digits].astype(np.int32) << sh).sum(axis=1)
pts = [int(x) for x in nums[(nums != 0) & (nums == norm)]]
pts.sort(key=lambda x: ((2053*x+17569) % 32768))
assert len(pts) == 4681
P = digits[pts]
all_d = (1 << len(P)) - 1
mul = [M[:, P[:, j]] for j in range(5)]
H = [0]*32768
for h in pts:
    z = digits[h]
    v = mul[0][z[0]] ^ mul[1][z[1]] ^ mul[2][z[2]] ^ mul[3][z[3]] ^ mul[4][z[4]]
    H[h] = int.from_bytes(np.packbits(v != 0, bitorder="little").tobytes(), "little")
    assert H[h].bit_count() == 4096

# For each six-tuple of first coordinates, tabulate its binary relations.
keys = np.arange(1 << 18, dtype=np.int32)
digit6 = [((keys >> (3*i)) & 7).astype(np.uint8) for i in range(6)]
rr = np.zeros((len(keys), 7), dtype=np.uint8)
cnt = np.zeros(len(keys), dtype=np.uint8)
v = np.zeros_like(cnt)
prev = 0
for step in range(1, 64):
    mask = step ^ (step >> 1)
    v ^= digit6[(prev ^ mask).bit_length()-1]
    zero = v == 0
    ix = np.flatnonzero(zero & (cnt < 7))
    rr[ix, cnt[ix]] = mask
    cnt += zero
    prev = mask
del digit6, keys

def component(p, e):
    return [int(M[P[p, i % 5], pw[(e*(i//5)) % 7]]) for i in range(35)]

first = np.array([component(p, 1) for p in range(len(P))], dtype=np.int32)
def find_seed(B, e):
    pos = (np.array(B)[None, :] + np.arange(5)[:, None]) % 35
    sig = sum(first[:, pos[:, i]] << (3*i) for i in range(6)).T
    ok = np.flatnonzero((cnt[sig] == 7).all(axis=0))
    if not len(ok):
        return None
    fs = np.zeros((5, 64), dtype=np.int32)
    for i in range(6):
        w = np.array([pw[(e*(int(x)//5)) % 7] << (3*(int(x)%5)) for x in pos[:, i]])
        fs[:, 1<<i:2<<i] = fs[:, :1<<i] ^ w[:, None]
    ids = norm[fs][np.arange(5)[:, None, None], rr[sig[:, ok]]].transpose(1, 0, 2).reshape(-1, 35)
    for r in np.flatnonzero((ids != 0).all(axis=1)):
        survivors = all_d
        for h in ids[r]:
            survivors &= H[h]
            if not survivors:
                break
        if survivors:
            return (e, int(ok[r]), (survivors & -survivors).bit_length()-1)
    return None

# Test a saved seed against every remaining affine class and multiplier.
# Two triples give a basis iff neither has a nonempty zero XOR and
# their sets of nonempty subset XORs are disjoint.
x, y, z = np.indices((64, 64, 64), dtype=np.uint8)
bit = np.uint64(1) << np.arange(64, dtype=np.uint64)
tri = bit[x] | bit[y] | bit[z] | bit[x^y] | bit[y^z] | bit[x^z] | bit[x^y^z]
del x, y, z
loc = ((np.asarray(reps, dtype=np.int16)[:, None, None, :]
        * np.asarray(U, dtype=np.int16)[None, :, None, None]
        + np.arange(5, dtype=np.int16)[None, None, :, None]) % 35).astype(np.uint8)

def columns(seed):
    e, a, d = seed
    return np.array([lo | (hi << 3) for lo, hi in zip(component(a, 1), component(d, e))],
                    dtype=np.uint8)

def coverage(seed, alive):
    c = columns(seed)[loc[alive]]
    l = tri[c[..., 0], c[..., 1], c[..., 2]]
    r = tri[c[..., 3], c[..., 4], c[..., 5]]
    return (((l & r) == 0) & (((l | r) & np.uint64(1)) == 0)).all(axis=2)

def text(p):
    return ''.join(str(int(x)) for x in P[p])

alive = np.arange(len(reps))
seeds, witnesses, failed = [], {}, []
while len(alive):
    pick = int(alive[0])
    B = reps[pick]
    # Multipliers act on k with slope u mod 7. Frobenius identifies
    # slopes 1,2,4. For e=3 the other slopes also swap the two factors;
    # for e=1 test a representative of the second slope orbit explicitly.
    seed = find_seed(B, 3) or find_seed(B, 1) or find_seed(tuple(3*x % 35 for x in B), 1)
    if seed is None:
        failed.append(pick)
        alive = alive[1:]
        continue
    good = coverage(seed, alive)
    hit = good.any(axis=1)
    assert hit[0]
    sid = len(seeds)
    seeds.append(seed)
    for rid, ui in zip(alive[hit], good[hit].argmax(axis=1)):
        witnesses[int(rid)] = (sid, U[int(ui)])
    alive = alive[~hit]

# Independent all-35-shift verification, using explicit subset XORs.
checks = 0
digest = hashlib.sha256()
ecount, eweight, seedhits = Counter(), Counter(), Counter()
for rid, (sid, u) in sorted(witnesses.items()):
    B = reps[rid]
    e, a, d = seeds[sid]
    c = columns(seeds[sid]).tolist()
    for t in range(35):
        sums = [0]
        for x in B:
            col = c[u*(x+t) % 35]
            sums += [s ^ col for s in sums]
        assert len(set(sums)) == 64, (B, t, u, e, text(a), text(d))
        checks += 1
    ecount[e] += 1
    eweight[e] += weights[rid]
    seedhits[sid] += 1
    digest.update(f"{','.join(map(str,B))}:{u}:{e}:{text(a)}:{text(d)}\n".encode())
assert len(witnesses) + len(failed) == len(reps)
print("certified classes by witness exponent:", dict(ecount))
print("certified labeled sets by witness exponent:", dict(eweight))
print("verified translates:", checks, "witness SHA256:", digest.hexdigest())
print("uncovered classes, labeled sets:", len(failed), sum(weights[i] for i in failed))
print("uncovered representatives:", [reps[i] for i in failed])
print("seed catalog in discovery order (e:a0..a4:d0..d4:first-hit classes):", len(seeds))
entries = [f"{e}:{text(a)}:{text(d)}:{seedhits[sid]}" for sid, (e,a,d) in enumerate(seeds)]
for i in range(0, len(entries), 6):
    print(" ".join(entries[i:i+6]))
if witnesses:
    for rid in sorted({min(witnesses), max(witnesses), sorted(witnesses)[len(witnesses)//2]}):
        sid, u = witnesses[rid]
        e, a, d = seeds[sid]
        print("example B,u,e,a,d:", reps[rid], u, e, text(a), text(d))
```
