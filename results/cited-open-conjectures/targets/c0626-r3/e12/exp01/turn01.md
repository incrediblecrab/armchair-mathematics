```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import base64, zlib
import numpy as np

def digits(k):
    return np.array(list(product(range(3), repeat=k)), dtype=np.int16).reshape(3**k, k)

def mask(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

D = [digits(k) for k in range(7)]
pw = 3**np.arange(5, -1, -1)
rows = D[6][D[6].sum(1) % 3 == 2]
assert len(rows) == 243
tail = (D[6][:, None, :] + rows[None, :, :]) % 3
pos, neg = tail.sum(2), ((-tail) % 3).sum(2)
del tail

@lru_cache(None)
def ok(s, p, n):
    # The new pivot is 1, or 2 in the opposite word.
    return mask((pos[s] + p + 1 != 15) & (neg[s] + n + 2 != 15))

order = [mask(rows[:, j] <= rows[:, j+1]) for j in range(5)]
allrows = (1 << len(rows)) - 1
reps = [(0,)*6]

for r in range(1, 6):
    k = r-1
    msgs = D[k]
    p, n = msgs.sum(1).tolist(), ((-msgs) % 3).sum(1).tolist()
    trans = [(D[r][:, perm] @ (3**np.arange(r-1, -1, -1))).tolist()
             for perm in permutations(range(r))]
    owners, new = {}, []
    for key in reps:
        allowed = allrows
        for j in range(5):
            if key[j] == key[j+1]:
                allowed &= order[j]
        suffix = ((msgs @ D[k][list(key)].T) % 3) @ pw
        for s, a, b in zip(suffix.tolist(), p, n):
            allowed &= ok(s, a, b)
            if not allowed:
                break
        while allowed:
            bit = allowed & -allowed
            allowed ^= bit
            row = rows[bit.bit_length()-1].tolist()
            child = tuple(3*c+t for c, t in zip(key, row))
            if child not in owners:
                i = len(new)
                new.append(child)
                for tr in trans:
                    owners[tuple(sorted(tr[c] for c in child))] = i
    reps = new
    print("rank, sorted-column presentations, row/column orbits:",
          r, len(owners), len(reps), flush=True)
    if r == 4:
        assert len(owners) == 45858

# Unmark the systematic basis at this stage only: tripled ternary words
# respect BOTH profiles regardless of the positions of their deficits.
# Basis exchange connects all bases. Later restore all deficit placements.
parent = list(range(len(reps)))
def root(i):
    while parent[i] != i:
        parent[i] = parent[parent[i]]
        i = parent[i]
    return i

p5 = 3**np.arange(4, -1, -1)
for idx, key in enumerate(reps):
    A = D[5][list(key)].T
    for i, j in zip(*A.nonzero()):
        a = A[:, j].copy()
        B = A.copy()
        B[:, j] = 0
        B[i, j] = 1
        pivot = B[i] * a[i] % 3
        B = (B - a[:, None]*pivot) % 3
        B[i] = pivot
        other = owners[tuple(sorted((p5 @ B).tolist()))]
        u, v = root(idx), root(other)
        if u != v:
            parent[max(u, v)] = min(u, v)

full = [key for i, key in enumerate(reps) if root(i) == i]
print("unmarked surviving W orbits:", len(full))
print("by number of identically zero coordinates:",
      sorted(Counter(key.count(0) for key in full).items()))
# Each record is six bytes: five-digit big-endian ternary columns of A0.
blob = base64.b64encode(zlib.compress(bytes(x for key in full for x in key), 9)).decode()
print("representative data:", blob if len(blob) <= 14000 else f"{len(blob)} base64 characters")
```
