```python
from itertools import permutations, product, combinations
import numpy as np

V = tuple(range(8))
F = tuple((i + 1) % 8 for i in V)
FULL = 255

def successor(c):
    s = [0] * len(c)
    for i, j in zip(c, c[1:] + c[:1]):
        s[i] = j
    return tuple(s)

def reach(adj, root, live):
    seen = todo = 1 << root
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length() - 1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def strong(adj, rev, live):
    root = (live & -live).bit_length() - 1
    return reach(adj, root, live) == live and reach(rev, root, live) == live

def equivalent_seconds(b):
    # Every isomorphism sends the fixed cycle to a Hamilton cycle of the union.
    def walk(path, used):
        u = path[-1]
        if used == FULL:
            if 0 not in (F[u], b[u]):
                return
            h = successor(path)
            other = tuple(b[i] if h[i] == F[i] else F[i] for i in V)
            u, length = other[0], 1
            while u != 0:
                u, length = other[u], length + 1
            if length == 8:
                for r in V:
                    p = path[r:] + path[:r]
                    yield tuple(p.index(other[i]) for i in p)
            return
        for v in (F[u], b[u]):
            if not (used >> v) & 1:
                yield from walk(path + (v,), used | (1 << v))
    return walk((0,), 1)

W = np.array([w for w in product((1, 2, 3), repeat=8)
              if sum(w) >= 13 and len(set(w)) > 1], dtype=np.int16)
orders = W.sum(axis=1)
sw = np.zeros((256, len(W)), dtype=np.int16)
for m in range(1, 256):
    bit = m & -m
    sw[m] = sw[m ^ bit] + W[:, bit.bit_length() - 1]

masks = sorted((m for m in range(256) if m.bit_count() <= 3),
               key=lambda m: (m.bit_count(), m))

def minimum_cut_cost(fails, forbidden=0):
    cuts = []
    for m in masks:
        if m & forbidden or any((m & t) == t for t in cuts):
            continue
        if fails(FULL ^ m):
            cuts.append(m)
    # A missing cutoff above 3 is immaterial for tests at k <= 4.
    return sw[cuts].min(axis=0) if cuts else np.full(len(W), 99, dtype=np.int16)

stats = {k: dict(degree=0, jointfree=0, strong_jointfree=0,
                 forest_jointfree=0, strong_forest_jointfree=0) for k in (3, 4)}
best, ties = {}, {}

def record(key, ok, score, cycle):
    if not ok.any():
        return
    m = int(score[ok].min())
    old = best.get(key)
    if old is not None and m > old[0]:
        return
    ids = np.flatnonzero(ok & (score == m))
    ties[key] = (ties.get(key, 0) if old and old[0] == m else 0) + len(ids)
    t = ids[orders[ids].argmin()]
    rec = (m, int(orders[t]), cycle, tuple(map(int, W[t])))
    if old is None or rec < old:
        best[key] = rec

seen = set()
disjoint = strong_bases = reps = 0
for p in permutations(range(1, 8)):
    c = (0,) + p
    b = successor(c)
    if any(F[i] == b[i] for i in V):
        continue
    disjoint += 1
    inv = tuple(b.index(i) for i in V)
    adj = [(1 << F[i]) | (1 << b[i]) for i in V]
    rev = [(1 << ((i-1) % 8)) | (1 << inv[i]) for i in V]
    if not all(strong(adj, rev, FULL ^ (1 << i)) for i in V):
        continue
    strong_bases += 1
    if b in seen:
        continue
    seen.update(equivalent_seconds(b))
    assert b in seen
    reps += 1

    intact = minimum_cut_cost(lambda live: not strong(adj, rev, live))
    outdeg = W[:, F] + W[:, b]
    indeg = W[:, tuple((i-1) % 8 for i in V)] + W[:, inv]
    edges = [(i, j) for i in V for j in (F[i], b[i])]
    costs = []
    for i, j in edges:
        adj[i] ^= 1 << j
        lam = minimum_cut_cost(lambda live: not (reach(adj, i, live) >> j) & 1,
                               (1 << i) | (1 << j))
        adj[i] ^= 1 << j
        costs.append(lam + W[:, i] + W[:, j] - 2)

    # In the unweighted bipartite representation every component is a cycle.
    components, used = [], set()
    for i in V:
        if i not in used:
            comp = []
            while i not in used:
                comp.append(i)
                used.add(i)
                i = inv[F[i]]
            components.append(comp)

    for k in (3, 4):
        hi, hj = outdeg > k, indeg > k
        deg = ((outdeg >= k) & (indeg >= k)).all(axis=1)
        jf = deg & (hi | hj).all(axis=1)
        ok = jf & (intact >= k)
        score = np.zeros(len(W), dtype=np.int16)
        cyclic = np.zeros(len(W), dtype=bool)
        for (i, j), cost in zip(edges, costs):
            heavy = hi[:, i] & hj[:, j]
            score += (heavy & (cost >= k)) * W[:, i] * W[:, j]
            cyclic |= heavy & (W[:, i] > 1) & (W[:, j] > 1)
        for i in V:
            cyclic |= (W[:, i] > 1) & hi[:, i] & hj[:, F[i]] & hj[:, b[i]]
            cyclic |= (W[:, i] > 1) & hj[:, i] & hi[:, (i-1) % 8] & hi[:, inv[i]]
        for comp in components:
            cyclic |= (hi[:, comp] & hj[:, [F[i] for i in comp]]).all(axis=1)
        # With these cycles excluded, every replicated nonisolated vertex
        # duplicates a leaf with a singleton neighbor, preserving the forest.
        for name, mask in [('degree', deg), ('jointfree', jf), ('strong_jointfree', ok),
                           ('forest_jointfree', jf & ~cyclic),
                           ('strong_forest_jointfree', ok & ~cyclic)]:
            stats[k][name] += int(mask.sum())
        record((k, 'all'), ok, score, c)
        record((k, 'forest'), ok & ~cyclic, score, c)

assert len(seen) == strong_bases
print("second cycles: tried, disjoint, strongly 2-connected, nonisomorphic bases:",
      5040, disjoint, strong_bases, reps)
print("nonuniform labeled weight vectors per base, total base-weight cases:",
      len(W), reps * len(W))
for k in (3, 4):
    print("k =", k, stats[k])
    for label in ('all', 'forest'):
        key = k, label
        print(label, "best (removable expanded arcs, n, second cycle, weights):",
              best.get(key), "attainments:", ties.get(key, 0))

def verify(k, rec):
    expected, n, c, w = rec
    b = successor(c)
    cls = []
    for i in V:
        cls.extend([i] * w[i])
    groups = [[x for x in range(n) if cls[x] == i] for i in V]
    g = [sum(1 << y for y in range(n) if cls[y] in (F[cls[x]], b[cls[x]]))
         for x in range(n)]
    rg = [sum(1 << x for x in range(n) if (g[x] >> y) & 1) for y in range(n)]
    pairs = [(rg[a[0]].bit_count(), g[a[0]].bit_count()) for a in groups]
    assert all(min(pair) >= k and pair != (k, k) for pair in pairs)
    lives = [((1 << n) - 1) ^ sum(1 << x for x in S)
             for r in range(k) for S in combinations(range(n), r)]
    assert all(strong(g, rg, live) for live in lives)
    removable, blockers = [], {}
    for i in V:
        for j in (F[i], b[i]):
            x, y = groups[i][0], groups[j][0]
            g[x] ^= 1 << y
            for live in lives:
                if ((live >> x) & (live >> y) & 1) and not (reach(g, x, live) >> y) & 1:
                    blockers[i, j] = tuple(z for z in range(n) if not (live >> z) & 1)
                    break
            else:
                removable.append((i, j, w[i] * w[j]))
            g[x] ^= 1 << y
    assert sum(a for _, _, a in removable) == expected
    print("verified k, n, arcs, deletion sets:", k, n, sum(x.bit_count() for x in g), len(lives))
    print("cycle, weights, class (in,out), removable (i,j,size):", c, w, pairs, removable)
    if expected == 0:
        print("BLOCKERS for first clone in each endpoint class, clones numbered consecutively from 0:",
              blockers)

for k, rec in sorted({(key[0], rec) for key, rec in best.items()}):
    verify(k, rec)
```
