```python
from collections import Counter
from functools import cache
from itertools import combinations
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def adjacency(n, edges):
    nb = [0] * n
    for u, v in edges:
        nb[u] |= 1 << v
        nb[v] |= 1 << u
    return nb

def connected(nb):
    seen = todo = 1
    while todo:
        b = todo & -todo
        new = nb[b.bit_length() - 1] & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen == (1 << len(nb)) - 1

# Gadget vertices 0..5 are the originals, 6 the subdivision, 7 the core vertex.
gadget = adjacency(8, [(u, v) for u in range(3) for v in range(3, 6)
                      if (u, v) != (0, 3)] + [(0, 6), (3, 6), (6, 7)])
gadget_table = Counter()
for c in range(256):
    s = [2 * ((c >> v) & 1) - 1 for v in range(8)]
    if all(sum(s[u] == s[v] for u in bits(gadget[v])) <= 1 for v in range(8)):
        gadget_table[(s[7], s[6], s[0] == s[3], sum(s[:6]), sum(s[:7]))] += 1
print("Gadget (core sign, port sign, deleted endpoints equal, original D, gadget D):",
      dict(sorted(gadget_table.items())))
assert gadget_table == Counter({(1, -1, False, 0, -1): 2, (-1, 1, False, 0, 1): 2})

V = list(combinations(range(1, 6), 2))
E = [(u, v) for u, v in combinations(range(10), 2) if set(V[u]).isdisjoint(V[v])]
print("Vertex and edge indices are zero-based:", V, E)

# Bit c of a bitset represents coloring c, whose black vertices are its set bits.
low = (1 << 1024) - 1
all11 = (1 << 2048) - 1
black = [sum(1 << c for c in range(2048) if (c >> v) & 1) for v in range(11)]

@cache
def local(v, neighbors):
    ok = all11
    for a, b in combinations(bits(neighbors), 2):
        ok &= (black[v] ^ black[a]) | (black[v] ^ black[b])
    return ok

def valid(nb):
    ok = low if len(nb) == 10 else all11
    for v, neighbors in enumerate(nb):
        ok &= local(v, neighbors)
    return ok

signs = (2 * ((np.arange(1024)[:, None] >> np.arange(10)) & 1) - 1).astype(np.int16)

def imbalance_bins(nb):
    w = np.array([a.bit_count() - 2 for a in nb], dtype=np.int16)
    ds = signs @ w
    limit = int(np.abs(w).sum())
    bins = {}
    for d in range(-limit, limit + 1, 2):
        p = int.from_bytes(np.packbits(ds == d, bitorder="little").tobytes(), "little")
        bins[d] = p | (p << 1024)  # The possible eleventh vertex has weight zero.
    return bins

stars = []
for u, v in E:
    i, = set(range(1, 6)) - set(V[u]) - set(V[v])
    c = sum(1 << t for t, pair in enumerate(V) if i in pair)
    white_edges = sum(1 << j for j, (a, b) in enumerate(E)
                      if not (c & ((1 << a) | (1 << b))))
    stars.append((c, white_edges))

counts = [Counter(), Counter()]
aggregate = [Counter(), Counter()]
examples = {}
witnesses = [Counter(), Counter()]

def inspect(mask, nb, bins, edge, split):
    ok = valid(nb)
    hist = {d: k for d, p in bins.items() if (k := (p & ok).bit_count())}
    assert sum(hist.values()) == ok.bit_count()
    best = min(map(abs, hist), default=float("inf"))
    counts[split][mask.bit_count(), best] += 1
    aggregate[split].update(hist)
    if best >= 2:
        examples.setdefault((split, best), (list(bits(mask)), edge if split else None, hist))
    if mask == (1 << 15) - 1 and not split:
        print("Full Petersen signed histogram:", hist)

    c, white_edges = stars[edge]
    c |= split << 10
    d = -2 + 2 * (white_edges & ~mask).bit_count()
    assert abs(d) <= 2 and ((ok & bins[d]) >> c) & 1, (mask, edge, split, c, d)
    witnesses[split][d] += 1
    return best

for mask in range(1 << 15):
    if mask.bit_count() < 9:
        continue
    retained = list(bits(mask))
    nb = adjacency(10, (E[j] for j in retained))
    if not connected(nb):
        continue
    bins = imbalance_bins(nb)
    if inspect(mask, nb, bins, retained[0], 0) != 2:
        continue
    for j in retained:
        u, v = E[j]
        sub = nb + [(1 << u) | (1 << v)]
        sub[u] = (sub[u] ^ (1 << v)) | (1 << 10)
        sub[v] = (sub[v] ^ (1 << u)) | (1 << 10)
        inspect(mask, sub, bins, j, 1)

for stage, name in enumerate(("connected cores", "single-edge subdivisions of minimum-2 cores")):
    totals = Counter()
    for (m, best), n in counts[stage].items():
        totals[best] += n
    print(name, "total:", sum(totals.values()), "by min |D|:", dict(sorted(totals.items())))
    print("By (retained edge count, min |D|):", dict(sorted(counts[stage].items())))
    print("Signed histogram summed over labeled cores:", dict(sorted(aggregate[stage].items())))
    print("Explicit star witness imbalances:", dict(sorted(witnesses[stage].items())))
print("First extremal examples (retained edge indices, subdivided edge index, signed histogram):",
      examples)
```
