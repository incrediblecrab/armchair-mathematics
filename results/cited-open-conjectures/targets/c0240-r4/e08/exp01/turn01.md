```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, gcd
import base64, hashlib, zlib
import networkx as nx

def rot(x, t, n):
    t %= n
    return ((x << t) | (x >> (n - t))) & ((1 << n) - 1)

def basis(xs):
    piv, keep = {}, []
    for x in xs:
        y = x
        while y:
            j = y.bit_length()
            if j not in piv:
                piv[j] = y
                keep.append(x)
                break
            y ^= piv[j]
    return tuple(keep)

def rank(xs):
    return len(basis(xs))

# Exact agreement-clique number. XOR translation lets a maximum clique contain 0.
fibers = Counter()
for u in range(128):
    s = u.bit_count()
    if s < 4:
        continue
    allowed = {x for x in range(128)
               if any(not (x & rot(u, t, 7)) for t in range(7))}
    g = nx.Graph()
    g.add_nodes_from(allowed)
    g.add_edges_from((x, y) for x, y in combinations(allowed, 2)
                     if (x ^ y) in allowed)
    maximum = max(map(len, nx.find_cliques(g)))
    fibers[s, maximum] += 1
    assert maximum == 1 << (7 - s)
print("fiber (|U|, exact maximum): labelled masks", sorted(fibers.items()), flush=True)

# Least binary mask in each affine orbit of B.
N = 21
ALL = (1 << N) - 1
units = [a for a in range(N) if gcd(a, N) == 1]
seen = bytearray(1 << N)
reps = []
for b in range(1 << N):
    if b.bit_count() != 12 or seen[b]:
        continue
    pos = [i for i in range(N) if b >> i & 1]
    orbit = set()
    for a in units:
        ab = sum(1 << (a*i % N) for i in pos)
        orbit.update(rot(ab, t, N) for t in range(N))
    assert min(orbit) == b
    for v in orbit:
        seen[v] = 1
    reps.append((b, len(orbit)))
assert sum(w for _, w in reps) == sum(seen) == comb(21, 12)
print("affine classes, labelled sets:", len(reps), sum(seen), flush=True)

# CRT lanes: i = position mod 7, j = position mod 3.
# pi(x) has low lane x_0 XOR x_2, high lane x_1 XOR x_2.
positions = [[next(p for p in range(21) if p % 7 == i and p % 3 == j)
              for j in range(3)] for i in range(7)]
units_pi = [(1 << (p % 7)) * (1, 128, 129)[p % 3] for p in range(21)]

def checks(b):
    rows = []
    for i, ps in enumerate(positions):
        m = sum(((b >> p) & 1) << j for j, p in enumerate(ps))
        lo, hi = 1 << i, 128 << i
        if m == 7:
            rows.extend((lo, hi))
        elif m in (3, 5, 6):
            rows.append({3: lo ^ hi, 5: lo, 6: hi}[m])
    return rows

# Enumerate all W invariant under shift +15 (cyclic rotation of both lanes).
# The two nontrivial simple binary C7 modules have dimension three.
ideals = set()
for x in range(1, 128):
    orbit = tuple(sorted({0} | {rot(x, j, 7) for j in range(7)}))
    if rank(orbit) == 3:
        ideals.add(orbit)
assert len(ideals) == 2
parts = [[(), (127,), (127 << 7,), (127 * 129,), (127, 127 << 7)]]
for ideal in sorted(ideals):
    orbits = set()
    for a, b in product(ideal, repeat=2):
        if a or b:
            orbits.add(tuple(sorted(rot(a, t, 7) | (rot(b, t, 7) << 7)
                                    for t in range(7))))
    assert len(orbits) == 9
    parts.append([()] + [basis(o) for o in sorted(orbits)]
                 + [basis([a for a in ideal] + [a << 7 for a in ideal])])

catalog = defaultdict(list)
for components in product(*parts):
    w = sum(components, ())
    if 5 <= len(w) <= 8:
        catalog[len(w)].append(w)
row_masks = [v << i for i in range(7) for v in (1, 128, 129)]
banks = {}
for k, ws in catalog.items():
    ws.sort()
    banks[k] = [{r: sum(((r & v).bit_count() & 1) << j for j, v in enumerate(w))
                 for r in row_masks} for w in ws]
print("invariant W catalog by dimension:", sorted((k, len(v)) for k,v in catalog.items()))

def projection_certificate(b):
    tests = [checks(rot(b, t, 21)) for t in (0, 7, 14)]
    k = len(tests[0])
    for j, images in enumerate(banks[k]):
        if all(rank(images[r] for r in test) == k for test in tests):
            w = catalog[k][j]
            # Independently build L_t from the original 21 coordinates, all shifts.
            for t in range(21):
                bt = rot(b, t, 21)
                lt = [v for p, v in enumerate(units_pi) if not (bt >> p & 1)]
                assert rank(lt) == 14-k and rank((*lt, *w)) == 14
            return k, j
    return k, 255

def anchor_pools(b):
    d = ALL ^ b
    blocks = list(dict.fromkeys(rot(d, t, 21) for t in range(21)))
    p = len(blocks)
    witnesses = {}
    for j, block in enumerate(blocks):
        tag = 1 << j
        x = block
        while True:
            witnesses[x] = witnesses.get(x, 0) | tag
            if not x:
                break
            x = (x - 1) & block
    counts = Counter(witnesses.values())
    anchors = {min(rot(a, t, p) for t in range(p))
               for a in counts if a & 1 and a.bit_count() >= 3}
    levels = defaultdict(list)
    for a, weight in counts.items():
        levels[a.bit_count()].append((a, weight))
    eligible = {m: [(q, n) for l, xs in levels.items() if l >= m for q, n in xs]
                for m in {a.bit_count() for a in anchors}}
    return [(sum(n for q, n in eligible[a.bit_count()] if q & a), a)
            for a in sorted(anchors)]

stats = Counter()
labelled = Counter()
cert_ids = bytearray()
examples = {}
hard = []
pool_record = (0, 0, 0)
for b, orbit_size in reps:
    k, idx = projection_certificate(b)
    s = 12 - k
    assert s == len({p % 7 for p in range(21) if b >> p & 1})
    cert_ids.append(idx)
    if idx != 255:
        method = "W"
        examples.setdefault(k, (b, catalog[k][idx]))
    else:
        pools = anchor_pools(b)
        cap, a = max(pools, default=(0, 0))
        pool_record = max(pool_record, (cap, b, a))
        bad = [(n, a) for n, a in pools if n >= 513]
        method = "pool" if not bad else "open"
        if bad:
            hard.append((b, k, len(bad), max(bad)))
    stats[s, method] += 1
    labelled[s, method] += orbit_size

print("(|U|, method): (affine classes, labelled sets)")
for key in sorted(stats):
    print(key, (stats[key], labelled[key]))
print("sample verified (B mask, W basis) by dimension:", sorted(examples.items()))
print("largest fallback pool (size, B mask, anchor witness mask):", pool_record)
print("open classes; first 40 (B mask, dim, surviving anchors, largest pool/anchor):",
      len(hard), hard[:40])
print("W certificate archive: one byte per increasing representative; 255 = no invariant W;")
print("otherwise zero-based index in the sorted dimension-specific catalog above.")
print("sha256", hashlib.sha256(cert_ids).hexdigest())
print("zlib/base85", base64.b85encode(zlib.compress(cert_ids, 9)).decode())
```
