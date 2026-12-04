```python
import itertools
import os
import tempfile
import numpy as np

work = tempfile.mkdtemp(prefix="four_clique_masks_")
print("tables directory:", work, flush=True)

# Bits 0..6: disjoint, a=c only, a=d only, b=c only, b=d only,
# identical ordered pair, reversed ordered pair.
def relation(a, b, c, d):
    ac, ad, bc, bd = a == c, a == d, b == c, b == d
    return np.select([ac & bd, ad & bc, ac, ad, bc, bd],
                     [5, 6, 1, 2, 3, 4], default=0).astype(np.uint32)

rows = np.array([[0, 1]], dtype=np.uint8)
for slot in range(2, 12):
    ceiling = rows.max(axis=1) + 1
    chunks = []
    for v in range(slot + 1):
        keep = ceiling >= v
        if slot % 2:
            keep &= rows[:, -1] != v
        if slot in (3, 7, 11):
            # The prefix ends in (a,b,c); appending d must give (c,d)!=(a,b).
            keep &= (rows[:, -1] != rows[:, -3]) | (v != rows[:, -2])
        part = rows[keep]
        if len(part):
            chunks.append(np.column_stack((part, np.full(len(part), v, np.uint8))))
    rows = np.concatenate(chunks)
    del chunks

used = rows.max(axis=1) + 1
for t in range(2, 13):
    # Independent check: expand orbits and count labeled choices in three blocks.
    orbit = 1
    total = 0
    for s in range(1, t + 1):
        orbit *= t - s + 1
        total += orbit * int(np.count_nonzero(used == s))
    q = t * (t - 1)
    assert total == (q * (q - 1))**3, (t, total)

def bit(i, j):
    return np.left_shift(np.uint32(1), relation(rows[:, 2*i], rows[:, 2*i+1],
                                               rows[:, 2*j], rows[:, 2*j+1]))

def link(i, j):
    positive = bit(i+1, j)
    negative = bit(i, j) | bit(i, j+1) | bit(i+1, j+1)
    return 128 * positive + negative, (positive & negative) == 0

u, good1 = link(0, 2)
v, good2 = link(2, 4)
w = bit(0, 4) | bit(0, 5) | bit(1, 4) | bit(1, 5)
good = good1 & good2
codes = ((u.astype(np.uint64) << 21) | (v.astype(np.uint64) << 7) | w)[good]
used_good = used[good]
print("AABBCC equality partitions:", len(rows), "consistent:", len(codes), flush=True)
del rows, u, v, w, good1, good2, good

T = np.array([(m & ~12) | ((m & 4) << 1) | ((m & 8) >> 1)
              for m in range(128)])
X, Y, Z = np.ogrid[:128, :128, :128]
ac_bits = [sum(1 << m for m in range(128) if not m & forbidden)
           for forbidden in range(128)]

def triangle_table(max_symbols):
    uniq = np.unique(codes[used_good <= max_symbols])
    by_descriptor = {}
    for packed in uniq.tolist():
        ab, bc, ac = packed >> 21, (packed >> 7) & 16383, packed & 127
        d = by_descriptor.setdefault(ab, {})
        d[bc] = d.get(bc, 0) | ac_bits[ac]
    matching = {}
    for ab, d in by_descriptor.items():
        for key in itertools.chain([ab], d):
            if key not in matching:
                pos, neg = divmod(key, 128)
                matching[key] = [m for m in range(128) if m & pos and not m & neg]
    masks = [[0] * 128 for _ in range(128)]
    for ab, d in by_descriptor.items():
        merged = [0] * 128
        for bc, ac_set in d.items():
            for m in matching[bc]:
                merged[m] |= ac_set
        for m in matching[ab]:
            masks[m] = [x | y for x, y in zip(masks[m], merged)]
    buf = b"".join(x.to_bytes(16, "little") for row in masks for x in row)
    path = np.unpackbits(np.frombuffer(buf, np.uint8), bitorder="little").reshape(128,128,128)
    return ~(path[X,Z,Y] | path[T[X],Y,Z] | path[Y,T[Z],X]).astype(bool), len(uniq)

for t in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12):
    allow, nd = triangle_table(t)
    mixed = allow[1:127, 1:127, 1:127]
    profile = [int(np.count_nonzero(mixed & (((X&1)+(Y&1)+(Z&1)) == d)[1:127,1:127,1:127]))
               for d in range(4)]
    np.save(os.path.join(work, f"tri{t}.npy"), np.packbits(allow.ravel()))
    print("t", t, "descriptors", nd, "mixed triangles without induced P6",
          int(mixed.sum()), "by disjoint-edge count", profile, flush=True)
```
