```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import prod
import numpy as np
from scipy.sparse import csr_matrix

def gaussian(n, k):
    return prod(3**(n-i)-1 for i in range(k)) // prod(3**(k-i)-1 for i in range(k))

def points(k):
    return np.array([v for v in product(range(3), repeat=k)
                     if next((x for x in v if x), 0) == 1], dtype=np.int16)

P = points(6)
powers = np.array([3**i for i in range(6)], dtype=np.int16)
pid = np.full(729, -1, dtype=np.int32)
pid[P @ powers] = pid[((-P) % 3) @ powers] = np.arange(len(P))
fiber = 3 * (np.count_nonzero(P[:, :3], axis=1) % 3) + np.count_nonzero(P, axis=1) % 3
N = (9, 6, 12)
assert np.bincount(fiber).tolist() == [
    (N[a]*N[(q-a) % 3] - int(a == q == 0)) // 2 for a in range(3) for q in range(3)]

total = sum(gaussian(6, d) for d in range(7))
assert total == 56632
membership = np.zeros((total, len(P)), dtype=np.uint8)
offset = [0]
end = 0
for d in range(7):
    C = points(d)
    for piv in combinations(range(6), d):
        free = [(i, j) for i, p in enumerate(piv) for j in range(p+1, 6) if j not in piv]
        count = 3**len(free)
        for start in range(0, count, 1024):
            n = min(count-start, 1024)
            R = np.zeros((n, d, 6), dtype=np.int16)
            for i, j in enumerate(piv):
                R[:, i, j] = 1
            digits = np.arange(start, start+n, dtype=np.int32)
            for i, j in free:
                R[:, i, j] = digits % 3
                digits //= 3
            if d:
                ids = pid[((C @ R) % 3) @ powers]
                assert ids.min() >= 0
                membership[end + np.arange(n)[:, None], ids] = 1
            end += n
    assert end-offset[-1] == gaussian(6, d)
    assert np.all(membership[offset[-1]:end].sum(axis=1) == (3**d-1)//2)
    offset.append(end)

keys = [row.tobytes() for row in np.packbits(membership, axis=1, bitorder="little")]
index = {k: i for i, k in enumerate(keys)}
assert len(index) == total
bits = [int.from_bytes(k, "little") for k in keys]
generators = []
for i, j in [(0, 1), (1, 2), (3, 4), (4, 5), (0, 0), (3, 3)]:
    D = P.copy()
    if i == j:
        D[:, i] = -D[:, i] % 3
    else:
        D[:, [i, j]] = D[:, [j, i]]
    perm = pid[D @ powers]
    assert np.array_equal(perm[perm], np.arange(len(P)))
    assert np.array_equal(fiber[perm], fiber)
    g = []
    for lo in range(0, total, 1024):
        rows = np.packbits(membership[lo:lo+1024][:, perm], axis=1, bitorder="little")
        g.extend(index[row.tobytes()] for row in rows)
    generators.append(g)

rep = [[] for _ in range(7)]
size = [[] for _ in range(7)]
label = [-1]*total
for d in range(7):
    for u in range(offset[d], offset[d+1]):
        if label[u] >= 0:
            continue
        j = len(rep[d])
        rep[d].append(u)
        stack = [u]
        label[u] = j
        n = 0
        while stack:
            w = stack.pop()
            n += 1
            for g in generators:
                v = g[w]
                if label[v] == -1:
                    label[v] = j
                    stack.append(v)
        size[d].append(n)
    assert sum(size[d]) == gaussian(6, d)
print("Subspace orbits by rank:", list(map(len, rep)), flush=True)

level = [[(bits[i], label[i]) for i in range(offset[d], offset[d+1])] for d in range(7)]
fb = [sum(1 << int(i) for i in np.flatnonzero(fiber == j)) for j in range(9)]
select = (np.arange(512, dtype=np.int64)[None, :] >> np.arange(9)[:, None]) & 1
counts = [np.array([[(bits[u] & f).bit_count() for f in fb] for u in rr]) @ select for rr in rep]
keep = [np.ones_like(c, dtype=bool) for c in counts]
inc = {}
for d in range(1, 7):
    for l in range(d):
        E = np.zeros((len(rep[d]), len(rep[l])), dtype=np.int64)
        for j, u in enumerate(rep[d]):
            U = bits[u]
            hist = Counter(o for B, o in level[l] if (B & U) == B)
            for o, n in hist.items():
                E[j, o] = n
            if l == d-1:
                # A nonspanning retained set is contained in an ambient hyperplane of U.
                keep[d][j] = (counts[d][j] > counts[l][list(hist)].max(axis=0))
        assert np.all(E.sum(axis=1) == gaussian(d, l))
        inc[d, l] = csr_matrix(E)

# Absolute chain-expansion bound, including intermediate sums in both recursions.
assert prod((3**j-1)//2 for j in range(1, 7)) * 2**5 * 2**6 * 2**6 < 2**63
aug = [np.ones((1, 1, 512), dtype=np.int64)]
mu = [np.ones((1, 512), dtype=np.int64)]
def lower_sum(d, l):
    return (inc[d, l] @ aug[l].reshape(len(rep[l]), -1)).reshape(len(rep[d]), l+1, 512)

for d in range(1, 7):
    F = np.zeros((len(rep[d]), d+1, 512), dtype=np.int64)
    M = np.zeros((len(rep[d]), 512), dtype=np.int64)
    for l in range(d):
        G = -((-1)**(d-l)) * lower_sum(d, l)
        for shift in range(d-l+1):
            F[:, shift:shift+l+1] += G
        M -= inc[d, l] @ mu[l]
    aug.append(F * keep[d][:, None, :])
    mu.append(M * keep[d])
    assert np.array_equal(aug[d][:, 0], (-1)**d * mu[d])

H = aug[6][0].copy()
for l in range(6):
    H[6-l:] += (-1)**(6-l) * lower_sum(6, l)[0]
valid = np.flatnonzero(keep[6][0]).tolist()
assert np.all(H[6, valid] == 0)
assert np.array_equal(H[:6, valid], H[5::-1, valid])
assert H[0, 511] == 3**15

def swap(m):
    return sum(1 << (3*((q-a) % 3)+q) for a in range(3) for q in range(3)
               if m & (1 << (3*a+q)))

gamma, ratio, delta = {}, {}, {}
for m in valid:
    a, h1, h2 = map(int, H[:3, m])
    b = h1 - 5*a
    c = h2 - 10*a - 3*b
    assert min(a, b, c) > 0
    gamma[m] = a, b, c
    ratio[m] = Fraction(4*a*c, b*b)
    delta[m] = b*b-4*a*c
assert all(gamma[m] == gamma[swap(m)] for m in valid)

best = max(ratio.values())
winners = [m for m in valid if ratio[m] == best]
print("Rank six:", len(valid), "skipped:", sorted(set(range(512))-set(valid)))
print("Above 4/5:", sum(r > Fraction(4,5) for r in ratio.values()),
      "above 1:", sum(r > 1 for r in ratio.values()), "minimum discriminant:", min(delta.values()))
print("Maximum:", best, float(best), "attained by:", winners)
for m in winners:
    T = [divmod(j, 3) for j in range(9) if m >> j & 1]
    flats = [sum(n for n, ok in zip(size[d], keep[d][:, m]) if ok) for d in range(7)]
    print("Mask:", m, "T:", T, "flats by rank:", flats, "gamma:", gamma[m],
          "H ascending:", H[:6, m].tolist(), "discriminant:", delta[m])
qonly = [m for m in valid if (m & 7) == ((m >> 3) & 7) == (m >> 6)]
qbest = max(qonly, key=ratio.get)
print("Best Q-only mask:", qbest, ratio[qbest], float(ratio[qbest]))
for k in range(1, 10):
    masks = [m for m in valid if m.bit_count() == k]
    if masks:
        m = max(masks, key=ratio.get)
        print("Fiber count:", k, "maximizing mask:", m, "ratio:", ratio[m], float(ratio[m]))
```
