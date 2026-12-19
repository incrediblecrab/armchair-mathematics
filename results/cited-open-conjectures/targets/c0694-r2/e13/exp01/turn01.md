```python
import itertools as it
import numpy as np
from collections import Counter

# One-lines: product xy is y[x]. Build H on its nine moving points.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return z

inv = [8] + [next(y for y in range(1, 8) if mul(x, y) == 1) for x in range(1, 8)] + [0]
hg9 = np.array([[x ^ 1 for x in range(8)] + [8],
                [mul(x, 2) for x in range(8)] + [8],
                inv, [mul(x, x) for x in range(8)] + [8]], dtype=np.uint8)
hs = [bytes(range(9))]
seen = set(hs)
for h in hs:
    for g in hg9:
        v = g[np.frombuffer(h, dtype=np.uint8)].tobytes()
        if v not in seen:
            seen.add(v)
            hs.append(v)
H9 = np.frombuffer(b''.join(hs), dtype=np.uint8).reshape(-1, 9)
assert len(H9) == 1512
hg = np.column_stack((np.tile([0, 1], (4, 1)), hg9 + 2)).astype(np.uint8)
kg = np.array([[(x+1) % 11 for x in range(11)],
               [(3*x) % 11 for x in range(11)]], dtype=np.uint8)

pop = np.array([i.bit_count() for i in range(512)], dtype=np.int32)
def rank9(p):
    mask = np.full(len(p), 511, dtype=np.int32)
    r = np.zeros(len(p), dtype=np.int32)
    for j in range(9):
        b = 1 << p[:, j].astype(np.int32)
        r = (9-j)*r + pop[mask & (b-1)]
        mask ^= b
    return r

all9 = np.fromiter(it.chain.from_iterable(it.permutations(range(9))),
                   dtype=np.uint8, count=362880*9).reshape(-1, 9)
cl9 = np.full(362880, -1, dtype=np.int32)
r9 = []
for r, p in enumerate(all9):
    if cl9[r] == -1:
        cl9[rank9(p[H9])] = len(r9)
        r9.append(p)
assert len(r9) == 240
r9 = np.array(r9)
R = np.empty((26400, 11), dtype=np.uint8)
for u, (a, b) in enumerate(it.permutations(range(11), 2)):
    block = R[240*u:240*(u+1)]
    block[:, :2] = [a, b]
    block[:, 2:] = np.array(sorted(set(range(11)) - {a, b}), dtype=np.uint8)[r9]

def cid(p):
    a, b = p[:, 0].astype(np.int32), p[:, 1].astype(np.int32)
    tail = p[:, 2:]
    small = tail - (tail > a[:, None]) - (tail > b[:, None])
    return (10*a+b-(b>a))*240 + cl9[rank9(small)]

assert np.array_equal(cid(R), np.arange(len(R)))
def right_orbits(gens):
    nbr = np.array([cid(g[R]) for g in gens]).T.tolist()
    labels = np.full(len(R), -1, dtype=np.int32)
    reps = []
    for i in range(len(R)):
        if labels[i] >= 0:
            continue
        d = len(reps)
        reps.append(i)
        labels[i] = d
        orbit = [i]
        for x in orbit:
            for y in nbr[x]:
                if labels[y] < 0:
                    labels[y] = d
                    orbit.append(y)
    return labels, np.array(reps)

hk, rk = right_orbits(kg)
hh, rh = right_orbits(hg)
assert len(rk) == 480 and np.all(np.bincount(hk) == 55)
odd = sum((R[:, i] > R[:, j]).astype(np.int16)
          for i, j in it.combinations(range(11), 2)) % 2 == 1
T = np.tile(np.arange(11, dtype=np.uint8), (55, 1))
for t, (i, j) in zip(T, it.combinations(range(11), 2)):
    t[i], t[j] = j, i
cover = np.zeros((480, 480), dtype=bool)
for d in np.flatnonzero(~odd[rk]):
    cover[d, hk[cid(R[rk[d]][T])]] = True
good = np.flatnonzero(cover.sum(axis=1) == 55)
pairs = np.array([(a,b) for a,b in it.combinations(good, 2)
                  if not np.any(cover[a] & cover[b])])
assert len(good) == 85 and len(pairs) == 8
seeds = R[rk[pairs]]
covers = cover[pairs[:,0]] | cover[pairs[:,1]]

# For each HqH, let r run over all its left-H coset representatives.
# q P_b intersects T P_a iff some H r seed_b K belongs to covers[a].
image = np.empty((8, 2, len(R)), dtype=np.int32)
for b in range(8):
    for k in range(2):
        image[b,k] = hk[cid(seeds[b,k][R])]
oddhh = np.flatnonzero(odd[rh])
ok = np.zeros((len(rh), 8, 8), dtype=bool)
for a in range(8):
    for b in range(8):
        hit = covers[a, image[b]].any(axis=0)
        ok[oddhh, a, b] = np.bincount(hh[hit], minlength=len(rh))[oddhh] == 0

sizes = np.bincount(hh)
active = np.flatnonzero(ok.any(axis=(1,2)))
print("H\\S11/K, good singletons, seed-pair IDs:", len(rk), len(good), pairs.tolist())
print("odd H\\S11/H size distribution (in left cosets):",
      sorted(Counter(map(int, sizes[oddhh])).items()))
print("compatible odd transports modulo H, by ordered packet types:")
print(np.einsum('d,dab->ab', sizes, ok.astype(np.int64)))
print("active H-double cosets:", len(active))
for d in active[:60]:
    bits = sum(1 << (8*a+b) for a in range(8) for b in range(8) if ok[d,a,b])
    print("class, size, q, pair mask:", d, sizes[d], ''.join(format(x,'x') for x in R[rh[d]]), hex(bits))
print("type seeds, in hex one-line notation:")
for a, sp in enumerate(seeds):
    print(a, *(''.join(format(x,'x') for x in p) for p in sp))
np.savez_compressed("fx16_sharedK_stage1.npz", R=R, cl9=cl9, H9=H9, hh=hh, rh=rh,
                    odd=odd, ok=ok, seeds=seeds, hg=hg, kg=kg)
```
