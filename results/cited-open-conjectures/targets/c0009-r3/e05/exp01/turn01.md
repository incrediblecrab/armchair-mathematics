```python
from itertools import batched, combinations, pairwise
from math import comb
import numpy as np

seed = [int(x, 16) for x in """
0 1 3 7 f 1f 3f 19 99 199 399 780 f99 800 3f80 7f80 e800 1e800 3e800 7e800
66 1f2000 300066 700066 ff2000 1f00066 3ff2000
""".split()]
n = len(seed)
assert n == 27 and sum(x.bit_count() for x in seed) == 141

def seed_red(i, j):
    i, j = sorted((i, j))
    return (seed[j] >> i) & 1

seed_blue = sum(not any(seed_red(u, v) for u, v in ((a,b),(b,c),(c,d),(d,a)))
                for a,b,c,d in combinations(range(n), 4))
assert seed_blue == 0

orders = [[(cut+i) % n for i in range(n)] for cut in range(n)]
red = [np.array([[seed_red(i,j) for j in order] for i in order], dtype=bool)
       for order in orders]
bits = [np.array([1 << i for i in order], dtype=np.uint32) for order in orders]
bad = [[] for _ in orders]
scanned = 0

for batch in batched(combinations(range(n), 8), 32768):
    s = np.asarray(batch, dtype=np.uint8).T.copy()
    a,b,c,d,e,f,g,h = s
    scanned += len(batch)
    for cut, r in enumerate(red):
        # Both orientations require the same four nested edges.
        common = r[a,h] & r[b,g] & r[c,f] & r[d,e]
        ordinary = r[h,b] & r[g,c] & r[f,d]
        reflected = r[a,g] & r[b,f] & r[c,e]
        hit = common & (ordinary | reflected)
        if hit.any():
            bad[cut].append(np.bitwise_or.reduce(bits[cut][s[:,hit]], axis=0))
assert scanned == comb(n, 8)

triples = list(combinations(range(n), 3))
best = comb(n, 8) + 1
cut_minima = []
ties = 0
for cut, chunks in enumerate(bad):
    masks = np.concatenate(chunks) if chunks else np.empty(0, dtype=np.uint32)
    # Bit q of miss[v] is set iff bad eight-set q omits original vertex v.
    miss = [int.from_bytes(np.packbits((masks & (1 << v)) == 0, bitorder="little")
                           .tobytes(), "little") for v in range(n)]
    scores = [(miss[i] & miss[j] & miss[k]).bit_count() for i,j,k in triples]
    assert sum(scores) == len(masks) * comb(n-8, 3)
    low = min(scores)
    cut_minima.append(low)
    if low < best:
        best = low
        winner = (cut, triples[scores.index(low)])
        ties = 0
    if low == best:
        ties += scores.count(low)

cut, deleted = winner
keep = [v for v in orders[cut] if v not in deleted]
rows = [sum(seed_red(keep[i], v) << i for i in range(j)) for j,v in enumerate(keep)]
assert len(rows) == 24

# Independent check on the renumbered K24, using the literal rank sequences.
def red24(i, j):
    return (rows[max(i,j)] >> min(i,j)) & 1

paths = [list(pairwise(map(int, seq))) for seq in ("07162534", "70615243")]
ordinary = reflected = overlap = checked8 = 0
example = None
for s in combinations(range(24), 8):
    checked8 += 1
    x, y = [all(red24(s[i], s[j]) for i,j in path) for path in paths]
    ordinary += x
    reflected += y
    overlap += x and y
    if (x or y) and example is None:
        seq = "07162534" if x else "70615243"
        example = tuple(keep[s[int(i)]] for i in seq)

blue = checked4 = 0
for a,b,c,d in combinations(range(24), 4):
    checked4 += 1
    blue += not (red24(a,b) or red24(b,c) or red24(c,d) or red24(d,a))
assert (checked8, checked4) == (735471, 10626)
assert ordinary + reflected - overlap == best and blue == 0

print("cut/triple pairs:", n * len(triples))
print("minimum by cut 0..26:", cut_minima)
print("global minimum:", best, "attaining pairs:", ties)
print("first attaining cut (first original label before deletion):", cut,
      "deleted original labels:", deleted)
print("K24 red masks:", " ".join(format(x, "x") for x in rows))
print("independent K24 check:", checked8, "eight-sets;",
      "ordinary:", ordinary, "reflected:", reflected, "both:", overlap,
      "union:", ordinary + reflected - overlap)
print(checked4, "four-sets; blue perimeters:", blue)
print("red path in original labels:", example)
```
