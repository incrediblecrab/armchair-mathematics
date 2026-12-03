```python
from itertools import product

rows = range(6)
colors = {1, 2, 3}

# In a block with exactly one colored end per spoke, bit r means
# u^r is empty and v^r is colored. Adjacent inner vertices cannot both
# be empty; neighboring blocks cannot have an empty u in the same row.
masks = [m for m in range(64)
         if all(((m >> r) & 1) or ((m >> ((r + 1) % 6)) & 1) for r in rows)]
pairs = {(a, b) for a in masks for b in masks if (a & b) == 0}

blocks = []
for m in sorted({a for a, b in pairs}):
    for labels in product((1, 2, 3), repeat=6):
        u = tuple(0 if (m >> r) & 1 else labels[r] for r in rows)
        v = tuple(labels[r] if (m >> r) & 1 else 0 for r in rows)
        if all(v[r] or {v[r-1], u[r], v[(r+1) % 6]} == colors for r in rows):
            blocks.append((m, u, v))

# Leave both ends open: every run in the full graph is represented,
# without making any assumption about the two exterior blocks.
paths = [(b,) for b in blocks]
counts = [len(paths)]
for length in range(2, 9):
    extended = []
    for path in paths:
        m, u, v = path[-1]
        for b in blocks:
            if (m, b[0]) not in pairs:
                continue
            if len(path) >= 2 and any(
                u[r] == 0 and {path[-2][1][r], v[r], b[1][r]} != colors
                for r in rows
            ):
                continue
            extended.append(path + (b,))
    paths = extended
    counts.append(len(paths))

bad = [p for p in paths if p[:2] != p[6:8]]
print("compatible ordered outer-zero masks:", sorted(pairs))
print("open runs by length 1 through 8:", counts)
print("eight-block runs failing (B0,B1)=(B6,B7):", len(bad))
if bad:
    print("first mismatch as (mask, outer labels, inner labels):", bad[0])
```
