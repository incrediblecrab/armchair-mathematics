```python
import itertools as it
import math
import os
import tempfile
import time
from collections import Counter
import numpy as np

start = time.monotonic()
def log(*args):
    print(*args, f"[{time.monotonic()-start:.1f}s]", flush=True)

def gf(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a << 1) ^ (0b1011 if a & 4 else 0)
        b >>= 1
    return c

h9 = [
    [x ^ 1 for x in range(8)] + [8],
    [gf(2, x) for x in range(8)] + [8],
    [8] + [next(y for y in range(1, 8) if gf(x, y) == 1) for x in range(1, 8)] + [0],
    [gf(x, x) for x in range(8)] + [8],
]
def group(gens):
    e = tuple(range(len(gens[0])))
    seen, todo = {e}, [e]
    while todo:
        p = todo.pop()
        for g in gens:
            u = tuple(g[i] for i in p)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return np.array(sorted(seen), dtype=np.uint8)

H9 = group(h9)
hg = np.array([[0, 1] + [x + 2 for x in g] for g in h9], dtype=np.uint8)
kg = np.array([[(x+1) % 11 for x in range(11)],
               [(3*x) % 11 for x in range(11)]], dtype=np.uint8)
assert len(H9) == 1512 and len(group(kg)) == 55

bit = 1 << np.arange(11, dtype=np.int32)
pop = np.array([i.bit_count() for i in range(2048)], dtype=np.uint8)
def rank(p):
    n = p.shape[1]
    rem = np.full(len(p), (1 << n)-1, dtype=np.int32)
    v = np.zeros(len(p), dtype=np.int32)
    for i in range(n-1):
        b = bit[p[:, i]]
        v = (n-i)*v + pop[rem & (b-1)]
        rem ^= b
    return v

def parity(p):
    v = np.zeros(len(p), dtype=np.uint8)
    for i, j in it.combinations(range(p.shape[1]), 2):
        v ^= p[:, i] > p[:, j]
    return v

def components(maps):
    lab = np.full(len(maps[0]), -1, dtype=np.int32)
    roots = []
    for i in range(len(lab)):
        if lab[i] >= 0:
            continue
        c = len(roots)
        roots.append(i)
        lab[i] = c
        todo = [i]
        while todo:
            x = todo.pop()
            for m in maps:
                y = m[x]
                if lab[y] < 0:
                    lab[y] = c
                    todo.append(y)
    return lab, np.array(roots, dtype=np.int32)

L = math.factorial(9)
s9 = np.fromiter(it.permutations(range(9)), dtype=np.dtype((np.uint8, 9)), count=L)
tail = np.full(L, -1, dtype=np.int32)
reps = []
for i in range(L):
    if tail[i] < 0:
        tail[rank(s9[i][H9])] = len(reps)
        reps.append(i)
assert len(reps) == 240 and np.all(np.bincount(tail) == 1512)
S = np.empty((26400, 11), dtype=np.uint8)
for j, (a, b) in enumerate(it.permutations(range(11), 2)):
    block = S[240*j:240*(j+1)]
    block[:, :2] = a, b
    rest = np.array(sorted(set(range(11)) - {a, b}), dtype=np.uint8)
    block[:, 2:] = rest[s9[reps]]

def sid(p):
    v = rank(p)
    return (v // L)*240 + tail[v % L]

assert np.array_equal(sid(S), np.arange(len(S)))
hd, hroot = components([sid(g[S]) for g in hg])
kd, kroot = components([sid(g[S]) for g in kg])
Q, D = S[hroot], S[kroot]
assert len(D) == 480 and np.all(np.bincount(kd) == 55)

edges = list(it.combinations(range(11), 2))
T = np.tile(np.arange(11, dtype=np.uint8), (55, 1))
for t, (i, j) in zip(T, edges):
    t[i], t[j] = j, i
near = [set(map(int, kd[sid(p[T])])) for p in D]
dp, qp = parity(D), parity(Q)
good = [i for i in range(480) if dp[i] == 0 and len(near[i]) == 55]
pack = [(i, j) for i, j in it.combinations(good, 2) if near[i].isdisjoint(near[j])]
assert (len(good), len(pack)) == (85, 8)
def hx(p):
    return ''.join(format(int(x), 'x') for x in p)
log("packets in index order:", [(hx(D[i]), hx(D[j])) for i, j in pack])
log("HqH counts by parity:", np.bincount(qp).tolist())

# For each q,a, compute exactly the H\G/K cells in H q P_a K.
def bits(indices):
    return sum(1 << int(i) for i in indices)
seed = {i: kd[sid(D[i][S])] for pair in pack for i in pair}
reach = []
for z in range(len(Q)):
    ix = np.flatnonzero(hd == z)
    reach.append([bits(np.union1d(seed[i][ix], seed[j][ix])) for i, j in pack])
hit = np.zeros(480, dtype=np.uint8)
for b, (i, j) in enumerate(pack):
    hit[list(near[i] | near[j])] |= 1 << b
assert not np.any(hit[dp == 0])

# Right K-cosets have unique first two images (0,1) or (0,2).
# Compute the orbits of left K on these normalized permutations.
norm = np.zeros((11, 11, 11), dtype=np.uint8)
squares = {pow(3, j, 11) for j in range(5)}
for a, b in it.permutations(range(11), 2):
    d = (b-a) % 11
    c = (1 if d in squares else 2)*pow(d, -1, 11) % 11
    assert c in squares
    norm[a, b] = [(x-a)*c % 11 for x in range(11)]
RK = np.empty((2*L, 11), dtype=np.uint8)
for j, d in enumerate((1, 2)):
    block = RK[j*L:(j+1)*L]
    block[:, :2] = 0, d
    rest = np.array(sorted(set(range(11)) - {0, d}), dtype=np.uint8)
    block[:, 2:] = rest[s9]
def rkid(p):
    v = np.take_along_axis(norm[p[:, 0], p[:, 1]], p, axis=1)
    d = v[:, 1]
    assert np.all((d == 1) | (d == 2))
    t = v[:, 2:]
    return (d.astype(np.int32)-1)*L + rank(t - 1 - (t > d[:, None]))
kmaps = []
for k in kg:
    m = np.empty(len(RK), dtype=np.int32)
    for lo in range(0, len(m), 32768):
        sl = slice(lo, lo+32768)
        m[sl] = rkid(RK[sl][:, k])
    kmaps.append(m)
rd, rroot = components(kmaps)
R, rsize = RK[rroot], np.bincount(rd)
rp = parity(R)
assert int(rsize.sum()) * 55 == math.factorial(11)
log("KrK counts by (parity, number of right K-cosets):",
    sorted(Counter(zip(rp.tolist(), rsize.tolist())).items()))

# In K-cell order, v[x] is the eight-bit membership mask of Hx in T P_b.
# Pull it back by right r, then OR over the 55 H-cosets of each HxK.
order = np.argsort(kd, kind="stable")
undo = np.argsort(order).astype(np.int32)
moves = {(i, j): undo[sid(t[S[order]])] for (i, j), t in zip(edges, T)}
base = hit[kd[order]]
assert np.array_equal(kd[order], np.repeat(np.arange(480), 55))
def factors(r):
    p = r.tolist()
    f = []
    for i in range(10):
        if p[i] != i:
            j = p.index(i)
            f.append((i, j))
            p[i], p[j] = p[j], p[i]
    return f

ok = []
tested = Counter()
for ri, r in enumerate(R):
    f = factors(r)
    v = base
    for t in reversed(f):
        v = v[moves[t]]
    if ri % 997 == 0 or rsize[ri] == 1:
        assert np.array_equal(v, hit[kd[sid(r[S[order]])]])
    cover = np.bitwise_or.reduce(v.reshape(480, 55), axis=1)
    s = 1 - int(rp[ri])
    tested[int(rsize[ri] == 1)] += 64 * int(np.count_nonzero(qp == s))
    common = int(np.bitwise_and.reduce(cover[dp == s]))
    if common == 255:
        continue
    for b in range(8):
        if common & (1 << b):
            continue
        blocked = bits(np.flatnonzero(cover & (1 << b)))
        for qi in np.flatnonzero(qp == s):
            for a, mask in enumerate(reach[qi]):
                if not (blocked & mask):
                    ok.append((int(qi), a, ri, b))

log("tested (outside normalizer, inside):", tested[0], tested[1])
log("compatible (outside normalizer, inside):",
    sum(rsize[r] != 1 for q, a, r, b in ok),
    sum(rsize[r] == 1 for q, a, r, b in ok))
summary = Counter((hx(Q[q]), hx(R[r]), int(rsize[r])) for q, a, r, b in ok)
log("surviving (q,r,number of right cosets): packet-pair counts", summary.most_common(100))
if len(ok) <= 256:
    print("compatible entries (q hex, source a, r hex, target b):",
          [(hx(Q[q]), a, hx(R[r]), b) for q, a, r, b in ok], flush=True)

path = os.path.join(tempfile.mkdtemp(prefix="fourpin-"), "table.npz")
np.savez(path, Hgens=hg, Kgens=kg, S=S, Q=Q, D=D, R=R, hd=hd, kd=kd,
         pack=np.array(pack), rsize=rsize, hit=hit,
         ok=np.array(ok, dtype=np.int32).reshape(-1, 4))
log("saved exact sparse compatibility table:", path)
```
