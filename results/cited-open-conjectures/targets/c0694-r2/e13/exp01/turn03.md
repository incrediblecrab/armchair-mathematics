```python
import itertools as it
import math
from collections import Counter
import numpy as np

def swap(n, i, j):
    p = np.arange(n, dtype=np.uint8)
    p[i], p[j] = j, i
    return p

def extend(p, n):
    return np.r_[p, np.arange(len(p), n, dtype=np.uint8)]

def gf_mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return z

inv = [8] + [next(y for y in range(1, 8) if gf_mul(x, y) == 1)
             for x in range(1, 8)] + [0]
gens = np.array([[x ^ 1 for x in range(8)] + [8],
                 [gf_mul(x, 2) for x in range(8)] + [8],
                 inv, [gf_mul(x, x) for x in range(8)] + [8]], dtype=np.uint8)
hs = [bytes(range(9))]
seen = set(hs)
for h in hs:
    for g in gens:
        v = g[np.frombuffer(h, dtype=np.uint8)].tobytes()
        if v not in seen:
            seen.add(v)
            hs.append(v)
H9 = np.frombuffer(b''.join(hs), dtype=np.uint8).reshape(-1, 9)
assert len(H9) == 1512
H = np.tile(np.arange(16, dtype=np.uint8), (1512, 1))
H[:, 2:11] = H9 + 2
K = np.array([[(pow(3, e, 11)*x+b) % 11 for x in range(11)] + list(range(11, 16))
              for e in range(5) for b in range(11)], dtype=np.uint8)

# Exact table and canonical seeds printed by turn 1; no filesystem dependency.
mask = 0x2330d06004088182
w = swap(12, 0, 1)
wH = {h[:12][w].tobytes() for h in H}
assert wH == {w[h[:12]].tobytes() for h in H}
seed_text = [
    ('0123457698a', '0213469587a'), ('012345869a7', '0213465a987'),
    ('012345a7869', '0213456a897'), ('0123465879a', '02134579a68'),
    ('012346857a9', '021345968a7'), ('012347569a8', '0213465a879'),
    ('012347658a9', '0213485796a'), ('0123479586a', '0213459a876')]
def type_ok(a, b):
    return (mask >> (8*a+b)) & 1

# Normalize the anchor to s_11=1. The unique surviving relative coset
# forces s_i=(11 i)w modulo right H whenever type_ok(anchor,b).
anchors = []
best = []
for a in range(8):
    anchor = (11, a, np.arange(12, dtype=np.uint8))
    nodes = [(i, b, w[swap(12, 11, i)]) for i in range(11)
             for b in range(8) if type_ok(a, b)]
    adj = [set() for _ in nodes]
    for u, v in it.combinations(range(len(nodes)), 2):
        i, b, s = nodes[u]
        j, c, t = nodes[v]
        if i == j:
            continue
        q = t[swap(12, i, j)[np.argsort(s)]]
        assert q[11] == 11 and np.array_equal(q, swap(12, w[i], w[j]))
        in_coset = q.tobytes() in wH
        assert in_coset == ({i, j} == {0, 1})
        if in_coset and type_ok(b, c):
            adj[u].add(v)
            adj[v].add(u)
    hist = Counter()
    def visit(chosen, avail):
        global best
        hist[1+len(chosen)] += 1
        if 1+len(chosen) > len(best):
            best = [anchor] + [nodes[u] for u in chosen]
        for u in sorted(avail):
            visit(chosen+[u], {v for v in avail & adj[u] if v > u})
    visit([], set(range(len(nodes))))
    anchors.append(hist)
    print("anchor", a, "assignments by number of slices", dict(sorted(hist.items())))
print("total normalized assignments", dict(sorted(sum(anchors, Counter()).items())))
print("largest witness (preimage, type, transport on 0..11, two seeds on 0..10):")
for i, a, s in best:
    print(i, a, ''.join(format(x, 'x') for x in s), *seed_text[a])

# Independently count the actual products of this witness in S16.
M = []
for i, a, s in best:
    s = extend(s, 16)
    assert np.array_equal(s[H], H[:, s])
    for text in seed_text[a]:
        p = extend(np.array([int(x, 16) for x in text], dtype=np.uint8), 16)
        m = p[s]
        assert m[i] == 11 and np.array_equal(m[12:], np.arange(12, 16))
        assert sum(int(m[u] > m[v]) for u, v in it.combinations(range(16), 2)) % 2 == 0
        M.append(m)
M = np.array(M)
T = np.array([swap(16, u, v) for u, v in it.combinations(range(16), 2)])

pop = np.array([i.bit_count() for i in range(512)], dtype=np.int32)
def rank9(p):
    rem = np.full(len(p), 511, dtype=np.int32)
    rank = np.zeros(len(p), dtype=np.int32)
    for j in range(9):
        b = 1 << p[:, j].astype(np.int32)
        rank = (9-j)*rank + pop[rem & (b-1)]
        rem ^= b
    return rank

cl9 = np.full(math.factorial(9), -1, dtype=np.int32)
nc9 = 0
for r, p in enumerate(it.permutations(range(9))):
    if cl9[r] < 0:
        cl9[rank9(np.array(p, dtype=np.uint8)[H9])] = nc9
        nc9 += 1
assert nc9 == 240 and np.all(np.bincount(cl9) == 1512)

def double_ids(perms):
    ids = np.full(len(perms), np.iinfo(np.int64).max, dtype=np.int64)
    for k in K:
        v = k[perms]
        key = np.zeros(len(v), dtype=np.int64)
        for j in (0, 1, 11, 12, 13, 14, 15):
            key = 16*key + v[:, j]
        rel = np.argsort(np.argsort(v[:, 2:11], axis=1), axis=1)
        ids = np.minimum(ids, 240*key + cl9[rank9(rel)])
    return ids

nc = len(np.unique(double_ids(M)))
npd = len(np.unique(double_ids(M[:, T].reshape(-1, 16))))
assert math.gcd(len(H), len(K)) == 1
assert nc == len(M) and npd == 120*nc
print("distinct H,K double cosets of centers, products:", nc, npd)
print("distinct centers, T16-products:", nc*len(H)*len(K), npd*len(H)*len(K))

# Check seven-image counts (four common pins plus three more) without
# expanding K. Every ordered output triple orbit is free under K.
P = it.permutations(range(12), 3)
outid = np.full((12, 12, 12), -1, dtype=np.int16)
orbits = []
for v in P:
    if outid[v] == -1:
        orbit = K[:, v]
        assert len(np.unique(orbit, axis=0)) == 55
        outid[tuple(orbit.T)] = len(orbits)
        orbits.append(v)
base = M[:, H].reshape(-1, 16)
all_hist, with11 = Counter(), Counter()
for I in it.combinations(range(12), 3):
    idx = outid[tuple(base[:, I].T)]
    bins = np.bincount(idx, minlength=len(orbits))
    for v, count in zip(orbits, bins):
        all_hist[int(count)] += 55
        if 11 in v:
            with11[int(count)] += 55
assert sum(all_hist.values()) == math.comb(12, 3)*math.perm(12, 3)
print("seven-image fibers: total, exactly 1512, empty, maximum occupancy:",
      sum(all_hist.values()), all_hist[1512], all_hist[0], max(all_hist))
print("occupancy histogram when one prescribed output is 11:", dict(sorted(with11.items())))
```
