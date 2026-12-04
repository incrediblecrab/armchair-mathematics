```python
import itertools
import os
import tempfile
import numpy as np

work = tempfile.mkdtemp(prefix="four_clique_masks_")
print("tables directory:", work, flush=True)

# Bits 0..6: disjoint, a=c, a=d, b=c, b=d, identical, reversed.
def relation(a, b, c, d):
    ac, ad, bc, bd = a == c, a == d, b == c, b == d
    return np.select([ac & bd, ad & bc, ac, ad, bc, bd],
                     [5, 6, 1, 2, 3, 4], default=0).astype(np.uint32)

# Restricted-growth strings: one representative per simultaneous symbol permutation.
rows = np.array([[0, 1]], dtype=np.uint8)
for slot in range(2, 12):
    ceiling = rows.max(axis=1) + 1
    chunks = []
    for v in range(slot + 1):
        keep = ceiling >= v
        if slot % 2:
            keep &= rows[:, -1] != v
        if slot in (3, 7, 11):  # the two vertices of a clique block are distinct
            keep &= (rows[:, -2] != rows[:, -4]) | (v != rows[:, -3])
        part = rows[keep]
        if len(part):
            chunks.append(np.column_stack((part, np.full(len(part), v, np.uint8))))
    rows = np.concatenate(chunks)
    del chunks
used = rows.max(axis=1) + 1

def bit(i, j):
    return np.left_shift(np.uint32(1), relation(rows[:, 2*i], rows[:, 2*i+1],
                                               rows[:, 2*j], rows[:, 2*j+1]))

# Class word AABBCC. A descriptor contains one required edge type and the
# union of forbidden chord types. Between A and C only nonedges are required.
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
print("distinct-vertex AABBCC partitions:", len(rows),
      "with consistent mask requirements:", len(codes), flush=True)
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
    # X=M01, Y=M02, Z=M12. Try each possible middle clique.
    allow = ~(path[X,Z,Y] | path[T[X],Y,Z] | path[Y,T[Z],X]).astype(bool)
    return allow, len(uniq)

for t in (3, 4, 5, 6, 8, 12):
    allow, nd = triangle_table(t)
    mixed = allow[1:127, 1:127, 1:127]
    profile = {}
    for d in range(4):
        selector = ((X % 2) + (Y % 2) + (Z % 2) == d)[1:127,1:127,1:127]
        profile[d] = int((mixed & selector).sum())
    np.save(os.path.join(work, f"tri{t}.npy"), np.packbits(allow.ravel()))
    print("t", t, "descriptors", nd, "P6-free mixed-mask triangles",
          int(mixed.sum()), "by number of disjoint-edge masks", profile, flush=True)
```
