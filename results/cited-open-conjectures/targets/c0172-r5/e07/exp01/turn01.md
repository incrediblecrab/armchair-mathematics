```python
from itertools import product, combinations
from pathlib import Path
from tempfile import mkdtemp
import pickle

work = Path(mkdtemp(prefix="grid3-", dir="."))
patterns = [p for p in product(range(4), repeat=4)
            if p[0] == 0 and all(p[i] <= 1 + max(p[:i]) for i in range(1, 4))]
assert len(patterns) == 15

def tile(o, length, marks):
    path = [o] + list(range(4, 4 + length - 1)) + [(o + 2) % 4]
    triangles = [(a, b, side) for a, b in zip(path, path[1:])
                 for side in ((o + 1) % 4, (o + 3) % 4)]
    n = 4 + length - 1
    faces = []
    for i, (a, b, c) in enumerate(triangles):
        if marks >> i & 1:
            faces.extend(((a, b, n), (b, c, n), (c, a, n)))
            n += 1
        else:
            faces.append((a, b, c))
    adj = [set() for _ in range(n)]
    for f in faces:
        for a, b in combinations(f, 2):
            adj[a].add(b)
            adj[b].add(a)
    return faces, adj

def maximal(rows):
    keep = []
    for a in sorted(set(rows), key=lambda x: (-x.bit_count(), x)):
        if not any((a & b) == a for b in keep):
            keep.append(a)
    return tuple(sorted(keep))

def included(A, B):
    return all(all(any((x & y) == x for y in bb) for x in aa)
               for aa, bb in zip(A, B))

raw, graphs, tables = {}, {}, [{} for _ in range(5)]
for length in (1, 2):
    for o in range(2):
        for marks in range(1 << (2 * length)):
            key = o, length, marks
            faces, adj = tile(*key)
            graphs[key] = faces, adj
            raw[key] = []
            for p in patterns:
                rows = set()
                for tail in product(range(4), repeat=len(adj)-4):
                    col = p + tail
                    masks = [0] * len(adj)
                    for v, ns in enumerate(adj):
                        for u in ns:
                            masks[v] |= 1 << col[u]
                    if all(masks[v].bit_count() >= min(3, len(adj[v]))
                           for v in range(4, len(adj))):
                        rows.add(tuple(masks[:4]))
                raw[key].append(tuple(sorted(rows)))
            for special in range(5):  # 4 = no degree-two skeleton corner
                tab = []
                for rows in raw[key]:
                    rr = []
                    for masks in rows:
                        if special < 4 and masks[special].bit_count() < min(3, len(adj[special])):
                            continue
                        rr.append(sum((15 if i == special or m.bit_count() >= 3 else m)
                                      << (4*i) for i, m in enumerate(masks)))
                    tab.append(maximal(rr))
                tables[special][key] = tuple(tab)

mins = []
for j, T in enumerate(tables):
    distinct = {}
    for key, t in T.items():
        distinct.setdefault(t, key)
    keep = [key for t, key in distinct.items()
            if not any(s != t and included(s, t) for s in distinct)]
    assert all(any(included(T[k], t) for k in keep) for t in T.values())
    mins.append(keep)
    print("corner", j, "distinct", len(distinct), "minima", len(keep), keep)

cells = [(4*r+c, 4*r+c+1, 4*r+c+5, 4*r+c+4)
         for r in range(3) for c in range(3)]
specials = [next((i for i, v in enumerate(s) if v in (0, 3, 12, 15)), 4)
            for s in cells]
with (work/"tiles.pkl").open("wb") as f:
    pickle.dump((patterns, graphs, raw, tables, mins, cells, specials), f)
from math import prod
print("ordered choices", prod(len(mins[j]) for j in specials))
print("workspace", work, flush=True)
```
