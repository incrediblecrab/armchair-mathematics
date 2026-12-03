```python
import base64
import time
import zlib
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod

import numpy as np

start = time.monotonic()

def words(d):
    return ((np.arange(3**d)[:, None] // (3**np.arange(d))) % 3).astype(np.int16)

V = {d: words(d) for d in (3, 4, 5)}
place = np.array([128**i for i in range(6)], dtype=np.int64)

def pack(rows):
    return rows @ place

def unpack(key):
    return ((key // place) % 128).astype(np.int16)

# At stage t, the previous pivot rows are e_0,...,e_(t-1).
# Rebase the next independent row p to e_t while fixing those rows.
def pivot_tables(d):
    v = V[d]
    tabs = np.zeros((d, len(v), len(v)), dtype=np.uint8)
    for t in range(d):
        for p in range(3**t, len(v)):
            j = t + np.flatnonzero(v[p, t:])[0]
            a = v.copy()
            a[:, [t, j]] = a[:, [j, t]]
            col = (a[:, t] * a[p, t]) % 3
            a = (a - col[:, None] * a[p]) % 3
            a[:, t] = col
            tabs[t, p] = a @ (3**np.arange(d))
    return tabs

drop = {n: np.array([[i for i in range(n) if i != j] for j in range(n)])
        for n in range(7, 11)}

def classes(seed_keys, d):
    n = d + 6
    piv = 3**np.arange(d)
    tabs = pivot_tables(d)
    todo = set(map(int, seed_keys))
    result = []
    while todo:
        key = todo.pop()
        original = np.r_[piv, unpack(key)]
        rows = original[None, :]
        for t in range(d):
            s, j = np.nonzero(rows >= 3**t)
            rest = rows[s[:, None], drop[n-t][j]]
            rows = tabs[t, rows[s, j][:, None], rest]
        images = pack(np.sort(rows, axis=1))
        todo.difference_update(images.tolist())

        # Independent check: orbit-stabilizer must recover the Gaussian binomial.
        c = Counter(map(int, original))
        numerator = int(np.count_nonzero(images == key)) * prod(factorial(x) for x in c.values())
        denominator = prod(c[int(x)] for x in piv)
        assert numerator % denominator == 0
        aut = numerator // denominator
        assert factorial(n) % aut == 0
        result.append((int(images.min()), factorial(n) // aut))

    labeled = sum(x for _, x in result)
    gaussian = prod(3**(n-1-i)-1 for i in range(d)) // prod(3**(d-i)-1 for i in range(d))
    assert labeled == gaussian, (d, labeled, gaussian)
    return sorted(result)

pre = np.array(list(combinations_with_replacement(range(27), 5)), dtype=np.uint8)
last = ((-1 - V[3][pre].sum(axis=1)) % 3) @ (3**np.arange(3))
ok = last >= pre[:, -1]
short = classes(pack(np.column_stack((pre[ok], last[ok]))), 3)
assert len(short) == 473
print("shortened classes, labeled:", len(short), sum(n for _, n in short), flush=True)

u = np.column_stack((V[5], (-1 - V[5].sum(axis=1)) % 3))
extensions = np.concatenate([pack(np.sort(unpack(k) + 27*u, axis=1)) for k, _ in short])
full = classes(np.unique(extensions), 4)
print("extensions, distinct systematic keys, permutation classes, labeled:",
      len(extensions), len(np.unique(extensions)), len(full), sum(n for _, n in full), flush=True)

units = np.array(list(combinations_with_replacement(range(10), 4)))
D = np.zeros((len(units), 10), dtype=np.int8)
np.add.at(D, (np.arange(len(D))[:, None], units), 1)
cap_id = np.where(D.max(axis=1) >= 3, D.argmax(axis=1), 10)
assert len(D) == 715 and np.bincount(cap_id).tolist() == [10]*10 + [615]

def matrix(key):
    return V[4][np.r_[3**np.arange(4), unpack(key)]]

failed = []
cap_misses = labeled_cap_misses = deficit_misses = 0
for key, orbit in full:
    H = (V[4] @ matrix(key).T) % 3
    good = H[np.isin(H.sum(axis=1), [12, 15])]
    # 0..9: one cap of one; 10: all caps two.
    bad = np.r_[~np.any(good <= 1, axis=0), len(good) == 0]
    count = int(bad.sum())
    if count:
        ids = np.flatnonzero(bad[cap_id])
        failed.append((key, ids))
        cap_misses += count
        labeled_cap_misses += orbit * count
        deficit_misses += len(ids)

print("3v stage: tested cap patterns, failed patterns, failed labeled patterns,",
      "affected classes, exact representative/deficit pairs to lift:",
      11*len(full), cap_misses, labeled_cap_misses, len(failed), deficit_misses, flush=True)

dirs = [a for a in V[4][1:] if a[np.flatnonzero(a)[0]] == 1]
shifts = np.zeros((243, 10), dtype=np.int16)
shifts[:, 4:9] = V[5]
shifts[:, 9] = -V[5].sum(axis=1) % 3
assert len(dirs) == 40

def bitset(b):
    padded = np.zeros((243, 192), dtype=np.uint8)
    padded[:, :162] = b
    return np.packbits(padded, axis=1).view(np.uint64)

def test_direction(W0, H, a, ids):
    plus = (W0 @ a + 3*(shifts[:, None, :] + H[None, :, :])) % 9
    x = np.concatenate((plus, (-plus) % 9), axis=1)
    length = x.sum(axis=2, dtype=np.int16)
    valid = bitset((length == 36) | (length == 45))
    masks = np.empty((10, 5, 243, 3), dtype=np.uint64)
    for i in range(10):
        for d in np.unique(D[ids, i]):
            if d:
                masks[i, d] = bitset(x[:, :, i] <= 8-d)
    joint = np.broadcast_to(valid, (len(ids), 243, 3)).copy()
    for j in range(4):
        i = units[ids, j]
        joint &= masks[i, D[ids, i]]
    return joint.any(axis=2).all(axis=1)

solved = Counter()
survivors = []
pending = []
directions_tried = 0
for key, ids in failed:
    W = matrix(key)
    H = (V[4] @ W.T) % 3
    W0 = W.copy()
    W0[-1] = (W0[-1] - W0.sum(axis=0)) % 9
    assert np.all(W0.sum(axis=0) % 9 == 0) and np.array_equal(W0 % 3, W)
    order = sorted(dirs, key=lambda a: -int(np.count_nonzero((W @ a) % 3)))
    for step, a in enumerate(order, 1):
        if time.monotonic() - start > 250:
            pending.extend((key, int(i)) for i in ids)
            break
        covered = test_direction(W0, H, a, ids)
        directions_tried += 1
        solved[step] += int(covered.sum())
        ids = ids[~covered]
        if len(ids) == 0:
            break
    else:
        survivors.extend((key, int(i)) for i in ids)

assert sum(solved.values()) + len(survivors) + len(pending) == deficit_misses
print("direction tests, certified pairs, failed all 40, unfinished:",
      directions_tried, sum(solved.values()), len(survivors), len(pending))
print("first covering direction (ordinal:pair count):", {k:v for k,v in sorted(solved.items()) if v})

def export(label, pairs):
    if not pairs:
        return
    # Group by canonical systematic key; one 715-bit little-endian mask per key.
    grouped = {}
    for key, i in pairs:
        grouped[key] = grouped.get(key, 0) | (1 << i)
    raw = b"".join(k.to_bytes(6, "little") + bits.to_bytes(90, "little")
                   for k, bits in sorted(grouped.items()))
    print(label, "classes:", len(grouped), "zlib/base85:", base64.b85encode(zlib.compress(raw, 9)).decode())

export("survivors", survivors)
export("pending", pending)
print("seconds:", round(time.monotonic()-start, 2))
```
