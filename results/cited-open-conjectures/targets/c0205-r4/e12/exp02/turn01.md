```python
from itertools import combinations
from collections import Counter
import numpy as np

I = range(8)
V = range(16)  # P_i = i, Q_i = 8+i
F = 65535
reps = [(9, 1)] + [(8+i, j) for i, j in [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7)]]
H = reps + [(v+8, u-8) for u, v in reps[1:]]
assert len(set(H)) == 13
M = []
for support in combinations(I, 3):
    M.append(tuple((i, i) for i in support))
    for a, b in combinations(support, 2):
        c, = set(support) - {a, b}
        M.append(((a, b), (b, a), (c, c)))
assert len({frozenset(m) for m in M}) == 224

# Enumerate unrestricted ordered cuts (X,S,Y), including asymmetric cuts
# for the fixed arc. Retain every cut crossing precisely one heavy arc
# if that arc is the chosen representative.
universe = np.arange(65536, dtype=np.uint16)
parts = [[] for _ in reps]
for a, b in combinations(V, 2):
    s = (1 << a) | (1 << b)
    x = universe[(universe & s) == 0]
    y = F ^ s ^ x
    cross = np.zeros_like(x)
    for h, (u, v) in enumerate(H):
        cross |= (((x >> u) & (y >> v) & 1) << h)
    for h in range(len(reps)):
        xx = x[cross == (1 << h)]
        if len(xx):
            parts[h].append((xx, np.full_like(xx, s)))
pc = np.array([v.bit_count() for v in range(256)], dtype=np.uint8)
hdeg = [sum(v == j for u, v in H) for j in I]
counts = np.zeros((224, 7), dtype=int)
fixed = Counter()

for h, chunks in enumerate(parts):
    x = np.concatenate([xx for xx, ss in chunks])
    s = np.concatenate([ss for xx, ss in chunks])
    y = F ^ x ^ s
    xp, xq, yp, yq = x & 255, x >> 8, y & 255, y >> 8
    sp, sq = pc[s & 255], pc[s >> 8]
    if h == 0:
        pure = (xp == 0) | (yq == 0)
        print("Fixed arc: heavy-only cuts", len(x), "pure-shore cuts",
              [(int(xx), int(ss), int(yy)) for xx,ss,yy in zip(x[pure],s[pure],y[pure])],
              "(X,S,Y bitmasks)", flush=True)

    # A single bit A_ij inserts BOTH P_i->P_j and Q_j->Q_i.
    # Maximal allowed row/column capacities give necessary degree tests:
    # even inserting every bit not forbidden by this cut must suffice.
    row = np.zeros((8, len(x)), dtype=np.uint8)
    col = np.zeros_like(row)
    for i in I:
        for j in I:
            if i != j:
                forbidden = (((xp >> i) & (yp >> j)) | ((xq >> j) & (yq >> i))) & 1
                row[i] += (1 - forbidden).astype(np.uint8)
                col[j] += (1 - forbidden).astype(np.uint8)
    col_ok = np.all(col >= np.array([4-d for d in hdeg])[:, None], axis=0)

    for t, m in enumerate(M):
        support = sum(1 << i for i, j in m)
        light_ok = np.ones(len(x), dtype=bool)
        for i, j in m:
            light_ok &= (((xp >> i) & (yq >> j) & 1) == 0)
        deg_ok = col_ok & np.all(row >= np.array([3-((support >> i) & 1) for i in I])[:, None], axis=0)

        # Missing-crossing tests directly from the two-vertex deletion
        # definition. W=X intersect P can exit only via S intersect P
        # or its own light arcs. Dually Z=Y intersect Q can be entered
        # only via S intersect Q or light arcs ending in Z. Each nonempty
        # shore needs >=3 external neighbors since its complement has >=8.
        bad_w = (xp != 0) & (sp + pc[xp & support] < 3)
        bad_z = (yq != 0) & (sq + pc[yq & support] < 3)
        ok = light_ok & deg_ok
        counts[t, h] = np.count_nonzero(ok & ~bad_w & ~bad_z)
        if h == 0:
            fixed["light-compatible"] += int(light_ok.sum())
            fixed["also degree-capable"] += int(ok.sum())
            fixed["W obstruction only"] += int((ok & bad_w & ~bad_z).sum())
            fixed["Z obstruction only"] += int((ok & ~bad_w & bad_z).sum())
            fixed["both obstructions"] += int((ok & bad_w & bad_z).sum())
            fixed["surviving cuts"] += int((ok & ~bad_w & ~bad_z).sum())

print("Fixed-arc (matching,cut) counts:", dict(fixed))
for h, (u, v) in enumerate(reps):
    c = counts[:, h]
    print(f"Q{u-8}->P{v}: placements with a remaining witness domain {sum(c>0)}/224;"
          f" min/max domain {c.min()}/{c.max()}")
alive = np.flatnonzero(np.all(counts > 0, axis=1))
print("Placements requiring joint SAT after empty-domain rejection:", len(alive))
if len(alive):
    print("Remaining placement indices:", alive.tolist())
```
