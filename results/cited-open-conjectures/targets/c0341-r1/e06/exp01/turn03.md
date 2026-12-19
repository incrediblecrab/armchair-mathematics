```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache, reduce
from operator import and_
import numpy as np

# Self-contained: no files from previous runs are needed.
start = time.monotonic()
pairs = [(0, 1), (0, 2), (1, 2)]
perms = list(it.permutations(range(3)))
edges = [(x, y) for x, y in it.combinations(range(6), 2) if x//2 != y//2]
def edge(x, y):
    return edges.index(tuple(sorted((x, y))))
faces = [tuple(2*j + ((f >> j) & 1) for j in range(3)) for f in range(8)]
face_edges = [[edge(v[j], v[k]) for j, k in pairs] for v in faces]

# A simple cycle uses either both paths of one edge, or a simple core cycle.
# On a core cycle, enumerate the minimum odd length for every signature.
cycles = []
valid = {}
for n in range(3, 7):
    q = np.arange(4**n, dtype=np.int32)
    even, odd = np.zeros_like(q), np.full_like(q, 100)
    for j in range(n):
        e = 2 + 2*((q >> (2*j)) & 3)
        o = 9-e
        even, odd = np.minimum(even+e, odd+o), np.minimum(odd+e, even+o)
    valid[n] = odd >= 9
    for v in it.permutations(range(6), n):
        if v[0] != min(v) or v[1] > v[-1]:
            continue
        p = list(zip(v, v[1:] + v[:1]))
        if all(x//2 != y//2 for x, y in p):
            cycles.append([edge(x, y) for x, y in p])

chunks = []
for low in range(0, 4**12, 1 << 18):
    a = np.arange(low, low+(1 << 18), dtype=np.int32)
    for cyc in cycles:
        t = np.zeros_like(a)
        for j, h in enumerate(cyc):
            t |= ((a >> (2*h)) & 3) << (2*j)
        a = a[valid[len(cyc)][t]]
    chunks.append(a)
a = np.concatenate(chunks)
nlabel = len(a)
del chunks
z = np.arange(4096, dtype=np.int32)
for p in perms:
    for flips in range(8):
        v = [2*p[x//2] + ((x & 1) ^ ((flips >> (x//2)) & 1)) for x in range(6)]
        lut = [np.zeros_like(z), np.zeros_like(z)]
        for j, (x, y) in enumerate(edges):
            lut[j//6] |= ((z >> (2*(j%6))) & 3) << (2*edge(v[x], v[y]))
        a = a[a <= (lut[0][a & 4095] | lut[1][a >> 12])]
labels = list(map(int, a))
D = (a[:, None] >> (2*np.arange(12))) & 3
rows = np.stack([D[:, i] + 4*D[:, j] + 16*D[:, k] for i, j, k in face_edges], axis=1).tolist()
active = sorted({s for row in rows for s in row})
print("eligible labeled / inequivalent / ordered seam signatures:",
      nlabel, len(rows), len(active), flush=True)
assert (nlabel, len(rows), len(active)) == (972622, 21977, 42)

# Obtain endpoint compatibility directly by Boolean powers of the disjointness
# matrix on the 35 three-subsets, including walks of exactly each path length.
colors = [x for x in range(128) if x.bit_count() == 3]
adj = np.array([[not (x & y) for y in colors] for x in colors], dtype=bool)
walk = [np.eye(35, dtype=bool)]
for _ in range(8):
    walk.append(walk[-1] @ adj)
allowed = [walk[2+2*d] & walk[7-2*d] for d in range(4)]
triples = list(it.product(range(35), repeat=3))
def key(t):
    x, y, z = (colors[i] for i in t)
    return tuple(m.bit_count() for m in (x & y, x & z, y & z, x & y & z))
first = {}
for t in triples:
    first.setdefault(key(t), t)
keys = sorted(first)
reps = [first[k] for k in keys]
ids = {k: i for i, k in enumerate(keys)}
O = np.array([ids[key(t)] for t in triples], dtype=np.uint8).reshape(35, 35, 35)
assert len(keys) == 35
def digits(s):
    return tuple((s >> (2*i)) & 3 for i in range(3))
free = [0]*64
for s in active:
    free[s] = sum(1 << r for r, t in enumerate(reps)
                  if all(allowed[d][t[i], t[j]] for d, (i, j) in zip(digits(s), pairs)))

sp, op = [], []
for p in perms:
    order = [pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs]
    sp.append([sum(digits(s)[j] << (2*i) for i, j in enumerate(order)) for s in range(64)])
    op.append([int(O[tuple(t[i] for i in p)]) for t in reps])
@lru_cache(None)
def permute(m, pi):
    return sum(1 << op[pi][r] for r in range(35) if m & (1 << r))
assert all(permute(free[s], pi) == free[sp[pi][s]] for s in active for pi in range(6))

powers = np.left_shift(np.uint64(1), np.arange(35, dtype=np.uint64))
@lru_cache(None)
def tables(m):
    good = np.array([(m >> r) & 1 for r in range(35)], dtype=np.uint64)[O]
    return tuple((np.moveaxis(good, j, -1) @ powers).tolist() for j in range(3))
@lru_cache(None)
def roots(m):
    return [(1 << r, *t) for r, t in enumerate(reps) if m & (1 << r)]

def project(P, candidates):
    # Fix a root representative (a,b,c). Choose opposite z, then y; test all
    # possibilities for opposite x by intersecting the four incident face tables.
    X, Y, Z = P[1][0], P[2][1], P[4][2]
    XY, XZ, YZ, XYZ = P[3][0], P[5][0], P[6][1], P[7][0]
    out = 0
    for bit, a, b, c in roots(candidates):
        xs, ys, zs = X[b][c], Y[a][c], Z[a][b]
        if not (xs and ys):
            continue
        while zs:
            lz = zs & -zs
            zs -= lz
            z = lz.bit_length()-1
            xx, yy = xs & XZ[b][z], ys & YZ[a][z]
            if not xx:
                continue
            while yy:
                ly = yy & -yy
                yy -= ly
                y = ly.bit_length()-1
                if xx & XY[y][c] & XYZ[y][z]:
                    out |= bit
                    break
            if out & bit:
                break
    return out

# Recompute the common kernel with the independent z,y,x elimination order.
# Save single-block tables in memory before taking intersections.
single = {s: {} for s in active}
H = free.copy()
for rnd in it.count(1):
    T = H.copy()
    prescribed = 0
    for i, row in enumerate(rows):
        P = [tables(H[s]) for s in row]
        for f, s in enumerate(row):
            m = project([P[f ^ j] for j in range(8)], H[s])
            T[s] &= m
            prescribed += H[s].bit_count()
            if rnd == 1:
                single[s].setdefault(m, (i, f))
    W = T.copy()
    for s in active:
        for pi in range(6):
            W[sp[pi][s]] &= permute(T[s], pi)
    lost = [(digits(s), keys[r]) for s in active for r in range(35) if (H[s] ^ W[s]) & (1 << r)]
    print("kernel round", rnd, "lost", len(lost), lost if len(lost) <= 5 else "",
          "sizes", sorted(Counter(W[s].bit_count() for s in active).items()), flush=True)
    assert all(W[s] for s in active)
    if W == H:
        assert all(permute(H[s], pi) == H[sp[pi][s]] for s in active for pi in range(6))
        print("verified prescribed root-orbit extensions:", prescribed,
              "over", len(rows)*8, "rooted centers", flush=True)
        break
    H = W

# Backpointer: (depth, center index, root face, root reordering, child masks).
witness = {}
base = {s: set() for s in active}
for s in active:
    for m, (i, f) in single[s].items():
        for pi in range(6):
            t, v = sp[pi][s], permute(m, pi)
            base[t].add(v)
            witness.setdefault((t, v), (1, i, f, pi, ()))
def minimal(ms):
    return {m for m in ms if not any(u != m and (u & m) == u for u in ms)}
prev = {s: minimal(ms) for s, ms in base.items()}
print("depth 1 antichain:", sum(map(len, prev.values())),
      "tables; multiplicities", sorted(Counter(map(len, prev.values())).items()), flush=True)

for depth in it.count(2):
    now = {s: ms.copy() for s, ms in prev.items()}
    meet = {s: reduce(and_, ms) for s, ms in prev.items()}
    choices = {s: sorted(ms, key=lambda m: (m.bit_count(), m)) for s, ms in prev.items()}
    count = Counter()
    for i, row in enumerate(rows):
        for f, s in enumerate(row):
            if H[s] in now[s]:
                continue
            sigs = [row[f ^ j] for j in range(8)]
            kids = [meet[t] for t in sigs]
            P = [tables(m) for m in kids]
            order = sorted((j for j in range(1, 8) if len(choices[sigs[j]]) > 1),
                           key=lambda j: len(choices[sigs[j]]))
            def visit(h, lower):
                count["branches tested"] += 1
                # Undecided children use their meet, giving a lower bound,
                # never a construction unless all remaining choices are singletons.
                m = lower | project(P, free[s] & ~lower)
                if any((v & m) == v for v in now[s]):
                    return
                if h == len(order):
                    count["new constructions"] += 1
                    for pi in range(6):
                        t, v = sp[pi][s], permute(m, pi)
                        if any((u & v) == u for u in now[t]):
                            continue
                        now[t] = {u for u in now[t] if (v & u) != v} | {v}
                        witness[t, v] = (depth, i, f, pi, tuple(kids[1:]))
                    return
                j = order[h]
                for v in choices[sigs[j]]:
                    kids[j], P[j] = v, tables(v)
                    visit(h+1, m)
                kids[j], P[j] = meet[sigs[j]], tables(meet[sigs[j]])
            visit(0, H[s])
    added = sum(len(now[s] - prev[s]) for s in active)
    removed = sum(len(prev[s] - now[s]) for s in active)
    print("depth", depth, "tables", sum(map(len, now.values())), "added", added,
          "removed", removed, "multiplicities", sorted(Counter(map(len, now.values())).items()),
          dict(count), "elapsed", round(time.monotonic()-start, 1), flush=True)
    if now == prev:
        break
    prev = now

# Independently replay the retained construction DAG without meet pruning
# or seeding project() with the kernel.
@lru_cache(None)
def replay(s, m):
    depth, i, f, pi, kids = witness[s, m]
    sigs = [rows[i][f ^ j] for j in range(8)]
    if kids:
        assert len(kids) == 7
        for t, v in zip(sigs[1:], kids):
            assert witness[t, v][0] < depth
            replay(t, v)
    masks = [free[sigs[0]], *(kids if kids else [free[t] for t in sigs[1:]])]
    v = project([tables(u) for u in masks], free[sigs[0]])
    assert sp[pi][sigs[0]] == s and permute(v, pi) == m
    return True

for s, ms in now.items():
    for m in ms:
        assert m and (m & H[s]) == H[s] and replay(s, m)
print("EXACT FIXED POINT; empty tables:", sum(0 in ms for ms in now.values()),
      "table sizes:", sorted(Counter(m.bit_count() for ms in now.values() for m in ms).items()),
      "signatures attaining kernel:", sum(H[s] in now[s] for s in active), flush=True)
print("canonical (signature, kernel, realizable minimal masks):")
for s in active:
    if digits(s) == tuple(sorted(digits(s))):
        print(digits(s), hex(H[s]), [hex(m) for m in sorted(now[s])])
```
