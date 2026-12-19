```python
from collections import Counter
from math import comb
from struct import pack
import base64
import hashlib
import zlib

N = 25
FULL = (1 << N) - 1
TARGET = 512

def rot(x, t):
    return ((x << t) & FULL) | (x >> (N - t))

def points(x):
    return [i for i in range(N) if x >> i & 1]

def affine_orbit(d):
    xs = points(d)
    orbit = set()
    for a in range(1, N):
        if a % 5:
            image = sum(1 << (a * x % N) for x in xs)
            orbit.update(rot(image, t) for t in range(N))
    return orbit

# Enumerate all nine-sets directly, so the step-5 test includes full cycles.
cycles = [sum(1 << j for j in range(i, N, 5)) for i in range(5)]
seeds = set()
flags = Counter()
full_cycle_seeds = 0
d = (1 << 9) - 1
while d <= FULL:
    u = (d & rot(d, 1)).bit_count() >= 6
    v = (d & rot(d, 5)).bit_count() >= 6
    flags[u, v] += 1
    if u or v:
        seeds.add(d)
    if v and any((d & c) == c for c in cycles):
        full_cycle_seeds += 1
    b = d & -d
    y = d + b
    d = y | (((d ^ y) // b) >> 2)
assert sum(flags.values()) == comb(25, 9)

classes = {}
while seeds:
    orbit = affine_orbit(seeds.pop())
    rep = min(orbit)
    assert rep not in classes
    classes[rep] = len(orbit)
    seeds.difference_update(orbit)

print("labelled flags (r1>=6,r5>=6):", sorted(flags.items()))
print("r5>=6 seeds containing a full step-5 cycle:", full_cycle_seeds)
print("high-overlap classes, labelled sets, remaining low-overlap sets:",
      len(classes), sum(classes.values()), comb(25, 9) - sum(classes.values()),
      flush=True)

def anchor_pools(d):
    witness = {}
    for t in range(N):
        block = rot(d, t)
        bit = 1 << t
        x = block
        while True:
            witness[x] = witness.get(x, 0) | bit
            if not x:
                break
            x = (x - 1) & block

    weight = Counter(witness.values())
    assert weight[FULL] == 1
    assert sum(p.bit_count() * w for p, w in weight.items()) == 25 * 512

    # Only normalize the location of the chosen anchor, never the family.
    seen = set()
    anchors = []
    for p in weight:
        if p & 1 and p.bit_count() >= 3 and p not in seen:
            orbit = [rot(p, t) for t in range(N)]
            seen.update(orbit)
            anchors.append(min(orbit))
    assert all(p.bit_count() < 3 or p in seen for p in weight)

    eligible = {}
    out = []
    for p in sorted(anchors):
        m = p.bit_count()
        if m not in eligible:
            eligible[m] = [(q, w) for q, w in weight.items()
                           if q.bit_count() >= m]
        # An admissible family with this minimum anchor uses only these holes.
        size = sum(w for q, w in eligible[m] if q & p)
        out.append((size, p))
    return out

by_overlap = {}
by_m = {}
hard = []
raw_bounds = bytearray()
records = hashlib.sha256()
for d, orbit_size in sorted(classes.items()):
    pools = anchor_pools(d)
    best, anchor = max(pools, key=lambda sp: (sp[0], -sp[1]))
    raw_bounds.extend(pack("<H", best))
    records.update(pack("<IHHI", d, orbit_size, best, anchor))
    r = max((d & rot(d, t)).bit_count() for t in range(1, N))
    row = by_overlap.setdefault(r, [0, 0, 0, 0])
    row[0] += 1
    row[1] += orbit_size
    row[2] = max(row[2], best)
    row[3] += best > TARGET
    for size, p in pools:
        m = p.bit_count()
        by_m[m] = max(by_m.get(m, 0), size)
    if best > TARGET:
        hard.append((d, best, [(p, s) for s, p in pools if s > TARGET]))

print("rmax -> [classes, labelled, largest pool, classes needing clique]:",
      sorted(by_overlap.items()))
print("minimum multiplicity -> largest pool:", sorted(by_m.items()))
print("classes and translation-inequivalent anchors needing clique:",
      len(hard), sum(len(a) for _, _, a in hard))
for d, best, a in sorted(hard, key=lambda item: (-item[1], item[0]))[:20]:
    print("hard D:", points(d), "largest pool:", best,
          "hard anchors by multiplicity:", sorted(Counter(p.bit_count() for p, _ in a).items()))

# Checkable per-class pool bounds, ordered by increasing least affine bitmask.
print("pool bounds (uint16 little-endian, zlib, base85):",
      base64.b85encode(zlib.compress(raw_bounds, 9)).decode())
print("SHA256 of <IHHI records (D, orbit size, pool bound, maximizing mask):",
      records.hexdigest())
```
