```python
from collections import deque
from itertools import permutations

radius = (1, 1, 2, 3)
cols = list(permutations(range(4), 2))  # (u_i, v_i); the spoke forces inequality

def ball(layer):
    start = (layer, 0)
    dist = {start: 0}
    queue = deque([start])
    while queue:
        a, i = queue.popleft()
        d = dist[a, i]
        if d == 3:
            continue
        step = 1 if a == 0 else 2
        for v in ((a, i-step), (a, i+step), (1-a, i)):
            if v not in dist:
                dist[v] = d + 1
                queue.append(v)
    return dist

dist = [ball(a) for a in range(2)]
assert max(abs(i) for ds in dist for a, i in ds) == 6
allow = {}
for d in range(1, 7):
    for x, old in enumerate(cols):
        allow[d, x] = sum(
            1 << y for y, new in enumerate(cols)
            if all(old[a] != new[b] or dist[a].get((b, d), 4) > radius[old[a]]
                   for a in range(2) for b in range(2))
        )

def extensions(w):
    mask = (1 << len(cols)) - 1
    for d, x in enumerate(reversed(w), 1):
        mask &= allow[d, x]
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

states = [()]
for k in range(1, 7):
    states = [w + (y,) for w in states for y in extensions(w)]
    print("legal words", k, len(states), flush=True)
idx = {w: i for i, w in enumerate(states)}
succ = [tuple(idx[w[1:] + (y,)] for y in extensions(w)) for w in states]
m = len(states)
print("T states, arcs:", m, sum(map(len, succ)), flush=True)

def advance(rows):
    # Boolean left multiplication by T, with each row an exact integer bitset.
    out = []
    for js in succ:
        row = 0
        for j in js:
            row |= rows[j]
        out.append(row)
    return tuple(out)

def power(k):
    rows = tuple(1 << i for i in range(m))
    for _ in range(k):
        rows = advance(rows)
    return rows

seen = {}
previous = None
rows = power(7)
for n in range(7, 128, 2):
    hits = [i for i, row in enumerate(rows) if (row >> i) & 1]
    print("n, positive diagonal entries, total ones:",
          n, len(hits), sum(row.bit_count() for row in rows), flush=True)
    if not hits:
        print("ALL-ZERO DIAGONAL: GP(%d,2)" % n)
        break
    if rows == previous:
        print("EXACT EQUALITY OF BOOLEAN POWERS:", n-2, n)
        break
    key = hash(rows)
    match = next((k for k in seen.get(key, ()) if rows == power(k)), None)
    if match is not None:
        print("EXACT EQUALITY OF BOOLEAN POWERS:", match, n)
        break
    seen.setdefault(key, []).append(n)
    previous = rows
    rows = advance(advance(rows))
else:
    print("No repeated power by the cutoff.")
```
