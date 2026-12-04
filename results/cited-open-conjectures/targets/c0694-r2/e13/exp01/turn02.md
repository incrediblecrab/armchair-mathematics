```python
import itertools as it
import math
import numpy as np
from collections import Counter

with np.load("fx16_sharedK_stage1.npz") as z:
    R, cl9, hh, odd, ok, seeds, hg = (
        z[k] for k in ("R", "cl9", "hh", "odd", "ok", "seeds", "hg")
    )

pop = np.array([i.bit_count() for i in range(512)], dtype=np.int32)
def rank9(p):
    mask = np.full(len(p), 511, dtype=np.int32)
    r = np.zeros(len(p), dtype=np.int32)
    for j in range(9):
        b = 1 << p[:, j].astype(np.int32)
        r = (9-j)*r + pop[mask & (b-1)]
        mask ^= b
    return r

def cid11(p):
    a, b = p[:, 0].astype(np.int32), p[:, 1].astype(np.int32)
    tail = p[:, 2:]
    small = tail - (tail > a[:, None]) - (tail > b[:, None])
    return (10*a+b-(b>a))*240 + cl9[rank9(small)]

def swap(n, i, j):
    p = np.arange(n, dtype=np.uint8)
    p[i], p[j] = j, i
    return p

def extend(p, n):
    return np.r_[p, np.arange(len(p), n, dtype=np.uint8)]

# Normalize s_11 to the identity by a common even input transport.
# Now s_i=(11 i)r, and the candidates rH are all the odd cosets.
rr = np.argsort(R[odd], axis=1).astype(np.uint8)
assert len(rr) == 13200
classes = hh[cid11(rr)]
counts = Counter()
best = []
for a in range(8):
    nodes = []
    for b in range(8):
        for r in rr[ok[classes, a, b]]:
            for i in range(11):
                s = extend(r, 12)[swap(12, 11, i)]
                assert s[i] == 11
                nodes.append((i, b, s))
    adj = [set() for _ in nodes]
    for u, v in it.combinations(range(len(nodes)), 2):
        i, b, s = nodes[u]
        j, c, t = nodes[v]
        if i == j:
            continue
        q = t[swap(12, i, j)[np.argsort(s)]]
        assert q[11] == 11
        d = hh[cid11(q[None, :11])[0]]
        if ok[d, b, c]:
            adj[u].add(v)
            adj[v].add(u)

    local = Counter()
    def visit(chosen, avail):
        global best
        local[len(chosen)+1] += 1
        if len(chosen)+1 > len(best):
            best = [(11, a, np.arange(12, dtype=np.uint8))]
            best.extend(nodes[u] for u in chosen)
        for u in sorted(avail):
            visit(chosen+[u], {v for v in avail & adj[u] if v > u})
    visit([], set(range(len(nodes))))
    counts.update(local)
    print("anchor", a, "assignments by total slices", dict(sorted(local.items())))

print("all normalized assignments by total slices:", dict(sorted(counts.items())))
print("maximum witness (slice, type, transport in hex):",
      [(i, a, ''.join(format(x, 'x') for x in s)) for i, a, s in best])

# Independently count the actual T16-products in this maximal partial witness.
# Its transports commute with H, so it suffices to classify H(t s p)K.
hg16 = np.array([extend(h, 16) for h in hg])
m = []
for i, a, s in best:
    s = extend(s, 16)
    assert np.array_equal(s[hg16], hg16[:, s])
    m.extend(extend(p, 16)[s] for p in seeds[a])
m = np.array(m)
T16 = np.array([swap(16, i, j) for i, j in it.combinations(range(16), 2)])
K16 = np.array([extend(np.array([(3**e*x+b) % 11 for x in range(11)],
                                dtype=np.uint8), 16)
                for e in range(5) for b in range(11)])

def double_ids(perms):
    # A complete H-left-orbit key: images of its seven fixed inputs,
    # followed by the H9-class of the relative ordering on the other nine.
    # Minimize over all 55 right K-actions for a complete double-coset key.
    ids = np.full(len(perms), np.iinfo(np.int64).max, dtype=np.int64)
    for k in K16:
        v = k[perms]
        key = np.zeros(len(v), dtype=np.int64)
        for j in (0, 1, 11, 12, 13, 14, 15):
            key = 16*key + v[:, j]
        rel = np.argsort(np.argsort(v[:, 2:11], axis=1), axis=1)
        ids = np.minimum(ids, 240*key + cl9[rank9(rel)])
    return ids

center_ids = double_ids(m)
product_ids = double_ids(m[:, T16].reshape(-1, 16))
assert math.gcd(1512, len(K16)) == 1
orbit_size = 1512*len(K16)
nc, npd = len(np.unique(center_ids)), len(np.unique(product_ids))
assert nc == len(m) and npd == 120*nc
print("distinct center and product double cosets:", nc, npd)
print("distinct even centers and T16-products:", nc*orbit_size, npd*orbit_size)
```
