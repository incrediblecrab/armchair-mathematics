```python
from pathlib import Path
from tempfile import gettempdir
from functools import cache
from collections import Counter

# Probe only the explicitly named artifact directory, not shared parent directories.
for p in sorted({Path("kalai16-8o1wanyx").resolve(),
                 (Path(gettempdir()) / "kalai16-8o1wanyx").resolve()}):
    if p.is_dir():
        names = sorted(q.name for q in p.iterdir())
        print("Named artifact directory:", p, "entries:", len(names), names[:80])
    else:
        print("Named artifact directory absent:", p)

# Test what is possible if "pool partition" means the bins contain only
# triangulations meeting the designated anchor. Triangulations with >=4 ears
# are permanently active, so one such outside witness suffices to exclude a chord.
n = 16
edges = [(i, j) for i in range(n) for j in range(i+2, n) if j-i < n-1]
idx = {d: k for k, d in enumerate(edges)}
bits = [1 << k for k in range(len(edges))]
ears = [int(j-i in (2, n-2)) for i, j in edges]

@cache
def low(i, j):
    if j == i+1:
        return ([0], [], [], [])
    k = idx.get((i, j))
    b, e = (0, 0) if k is None else (bits[k], ears[k])
    out = ([], [], [], [])
    for t in range(i+1, j):
        L, R = low(i, t), low(t, j)
        for x in range(4-e):
            for y in range(4-e-x):
                if not R[y]:
                    continue
                dest = out[e+x+y]
                for left in L[x]:
                    base = left | b
                    dest.extend(base | right for right in R[y])
    return out

levels = low(0, n-1)
assert [len(z) for z in levels] == [0, 0, 32768, 360448]
remaining = set(levels[2]) | set(levels[3])
del levels
low.cache_clear()

perms = [[bits[idx[tuple(sorted(((s*i+r) % n, (s*j+r) % n)))]]
          for i, j in edges] for s in (1, -1) for r in range(n)]

# For a forbidden anchor, best[n*l+i] is the maximum original ear count on
# the clockwise span of length l from i, including its base if it is an ear.
steps = []
for l in range(2, n-1):
    for i in range(n):
        j = (i+l) % n
        k = idx[tuple(sorted((i, j)))]
        splits = [(n*t+i, n*(l-t)+(i+t) % n) for t in range(1, l)]
        steps.append((n*l+i, bits[k], ears[k], splits))
sides = [(n*(j-i)+i, n*(n-j+i)+j, bits[k], ears[k])
         for k, (i, j) in enumerate(edges)]

def permanent_holes(a):
    best = [-100] * (n*n)
    best[n:2*n] = [0]*n
    for pos, b, ear, splits in steps:
        if not (a & b):
            m = max(best[u] + best[v] for u, v in splits)
            if m >= 0:
                best[pos] = m + ear
    # Glue the two spans along d; a base ear was counted on both sides.
    return [k for k, (u, v, b, ear) in enumerate(sides)
            if not (a & b) and best[u]+best[v]-ear < 4]

orbits, labelled = Counter(), Counter()
examples = []
while remaining:
    a = remaining.pop()
    used = [k for k, b in enumerate(bits) if a & b]
    assert len(used) == n-3
    orbit = {sum(p[k] for k in used) for p in perms}
    remaining.difference_update(orbit)
    holes = permanent_holes(a)
    key = (sum(ears[k] for k in used), len(holes))
    orbits[key] += 1
    labelled[key] += len(orbit)
    if holes and len(examples) < 3:
        examples.append(([edges[k] for k in used], [edges[k] for k in holes]))

assert sum(labelled.values()) == 393216
print("(anchor ears, non-anchor chords lacking a permanent outside witness)"
      " -> (orbits, labelled anchors):")
for key in sorted(orbits):
    print(key, (orbits[key], labelled[key]))
if examples:
    print("Examples (anchor, unsupported non-anchor chords):", examples)
else:
    print("For every low-ear anchor a, every chord outside a occurs in a "
          "permanently active triangulation disjoint from a.")
    print("Therefore a partition confined to a's pool can certify only a in "
          "this orientation, even after arbitrary low-ear removals.")
    print("Lower bound on unpeeled labelled members if all 269 lists are "
          "confined to single-anchor pools:", 393216 - 269*32)
```
