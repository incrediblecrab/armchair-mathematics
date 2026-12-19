```python
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx
import numpy as np

# One marked deletion per parent: all 14 eight-vertex and 50 nine-vertex
# sphere triangulations. Distinct parents give inequivalent marked disks,
# since coning the outer rim recovers the parent.
def triangulations(n):
    seed = nx.complete_graph(4)
    for v in range(4, n):
        seed.add_edges_from((v, u) for u in (0, 1, v - 1))
    queue, buckets = [], defaultdict(list)

    def insert(g):
        key = tuple(sorted((g.degree(v), tuple(sorted(g.degree(w) for w in g[v])))
                           for v in g))
        if not any(nx.is_isomorphic(g, h) for h in buckets[key]):
            buckets[key].append(g)
            queue.append(g)

    insert(seed)
    for g in queue:
        ok, emb = nx.check_planarity(g)
        assert ok
        rot = tuple(tuple(emb.neighbors_cw_order(v)) for v in range(n))
        for u, v in sorted(tuple(sorted(e)) for e in g.edges()):
            r = rot[u]
            k = r.index(v)
            a, b = r[k - 1], r[(k + 1) % len(r)]
            assert set(emb.traverse_face(u, v)) in ({u, v, a}, {u, v, b})
            if not g.has_edge(a, b):
                h = g.copy()
                h.remove_edge(u, v)
                h.add_edge(a, b)
                insert(h)
        yield g, rot

def rooted_code(rot, cap, y, direction):
    queue, label, parent, rows = [cap], {cap: 0}, {cap: y}, []
    for v in queue:
        r = rot[v]
        i = r.index(parent[v])
        row = [r[(i + direction * j) % len(r)] for j in range(len(r))]
        for w in row:
            if w not in label:
                label[w] = len(queue)
                parent[w] = v
                queue.append(w)
        rows.append(tuple(label[w] for w in row))
    return tuple(rows)

def choose_mark(g, rot):
    best = None
    for cap, rim in enumerate(rot):
        for i, y in enumerate(rim):
            x, z = rim[i - 1], rim[(i + 1) % len(rim)]
            if g.has_edge(x, z):
                continue
            # Favor off-path demands that force many distinct inequalities;
            # then favor small shared neighborhoods.
            forced = set()
            for v in set(g) - {cap, x, y, z}:
                nbr = sorted(set(g[v]) - {cap})
                if len(nbr) <= 3:
                    forced.update(combinations(nbr, 2))
            code = min(rooted_code(rot, cap, y, s) for s in (-1, 1))
            rank = (-len(forced), sum(g.degree(v) - 1 for v in (x, y, z)), code)
            if best is None or rank < best:
                best = rank
    assert best is not None
    return best[-1]

def disk(code):
    # The canonical cap is 0, with rim (1,2,...,d) and marked middle 1.
    path = (2, 1, len(code[0]))
    order = path + tuple(v for v in range(1, len(code)) if v not in path)
    ren = {v: i for i, v in enumerate(order)}
    rot = tuple(tuple(ren[w] for w in code[v] if w != 0) for v in order)
    rim = tuple(ren[w] for w in code[0])
    assert 2 not in rot[0] and 1 in rot[0] and 1 in rot[2]
    return rot, rim

codes = []
for n, expected in ((8, 14), (9, 50)):
    group = [choose_mark(g, r) for g, r in triangulations(n)]
    assert len(group) == len(set(group)) == expected
    codes.extend(sorted(group))
disks = list(map(disk, codes))
N = len(disks)
patterns = ((0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2))
names = ("AAA", "AAB", "ABA", "ABB", "ABC")
weights = np.array([4, 12, 12, 12, 24], dtype=np.int64)
pop = np.array([v.bit_count() for v in range(16)], dtype=np.uint8)
orders = ((0,1,2), (2,1,0))
F = np.zeros((N, 2, 5, 4096), dtype=np.int64)
stand = np.zeros((N, 2, 5), dtype=np.int64)
degree = np.array([[len(r) for r in rot[:3]] for rot, rim in disks])

for i, (rot, rim) in enumerate(disks):
    outside = np.array(list(product(range(4), repeat=len(rot)-3)), dtype=np.uint8)
    bits = np.empty((len(outside), len(rot)), dtype=np.uint8)
    bits[:, 3:] = 1 << outside
    demand = np.minimum(3, [len(row) for row in rot])
    for ori, order in enumerate(orders):
        for t, pat in enumerate(patterns):
            bits[:, order] = 1 << np.array(pat, dtype=np.uint8)
            m = np.stack([np.bitwise_or.reduce(bits[:, row], axis=1)
                          for row in rot], axis=1)
            ok = np.all(pop[m[:, 3:]] >= demand[3:], axis=1)
            stand[i, ori, t] = np.count_nonzero(ok & np.all(pop[m[:, :3]] >= demand[:3], axis=1))
            a, b, c = m[ok][:, order].astype(np.int64).T
            F[i, ori, t] = np.bincount(256*a + 16*b + c, minlength=4096)

solo = stand @ weights
assert np.array_equal(solo[:, 0], solo[:, 1])
print("patches by size:", dict(Counter(len(rot) for rot, rim in disks)))
print("individually colorable:", int(np.sum(solo[:, 0] > 0)),
      "range of labeled standalone coloring counts:", (int(solo.min()), int(solo.max())))

# Shared duplicates are y at each end, and x,z at the middle. Compute
# demands from these actual glued degrees, not the standalone demands.
for order in orders:
    finaldeg = degree[:, None, :] + degree[None, :, :][:, :, order] - [1, 2, 1]
    assert np.all(np.minimum(finaldeg, 3) == 3)

vals = np.arange(16)
R = (pop[vals[:, None] | vals[None, :]] >= 3).astype(np.int64)

def partner_counts(rows):
    a = rows.reshape(-1, 16, 16, 16)
    for axis in (1, 2, 3):
        a = np.moveaxis(np.moveaxis(a, axis, -1) @ R.T, -1, axis)
    return a.reshape(-1, 4096)

joined = np.empty((N, N, 2, 5), dtype=np.int64)
matched = np.empty_like(joined)
for ori in range(2):
    for t in range(5):
        a, b = F[:, 0, t], F[:, ori, t]
        joined[:, :, ori, t] = a @ partner_counts(b).T
        matched[:, :, ori, t] = a.sum(1)[:, None] * b.sum(1)[None, :]
assert np.all((0 <= joined) & (joined <= matched))
ii, jj = np.triu_indices(N)
J, M = joined[ii, jj], matched[ii, jj]
total = J @ weights
print("unordered pairs including self, each in both orientations:", total.size)
print("empty joins:", int(np.sum(total == 0)))
print("histogram #viable path patterns per oriented gluing:",
      sorted(Counter(map(int, (J > 0).sum(axis=2).ravel())).items()))
print("pattern: common, survives join, common but blocked, has both compatible and incompatible extensions")
for t, name in enumerate(names):
    a, b = M[:, :, t], J[:, :, t]
    print(name, *(int(np.sum(k)) for k in ((a > 0), (b > 0), (a > 0) & (b == 0), (b > 0) & (b < a))))
print("range of labeled glued coloring counts:", int(total.min()), int(total.max()))

# Independently enumerate the least-colorable glued graph directly.
p, ori = map(int, np.unravel_index(np.argmin(total), total.shape))
i, j = int(ii[p]), int(jj[p])
A, B = disks[i][0], disks[j][0]
bmap = orders[ori] + tuple(range(len(A), len(A)+len(B)-3))
adj = [set() for _ in range(len(A)+len(B)-3)]
for v, row in enumerate(A):
    adj[v].update(row)
for v, row in enumerate(B):
    adj[bmap[v]].update(bmap[w] for w in row)
adj = [tuple(sorted(row)) for row in adj]
print("minimum case, patch IDs and right path order:", i, j, orders[ori])
for label, k in (("left", i), ("right", j)):
    print(label, "rotation:", disks[k][0], "outer rim:", disks[k][1], "path: (0,1,2)")
print("minimum case per fixed pattern: matched extensions", M[p, ori].tolist(),
      "compatible extensions", J[p, ori].tolist())

d = len(adj)-3
shift = 2*np.arange(d, dtype=np.uint32)
need = np.minimum(3, [len(row) for row in adj])
direct, witness = [], None
for pat in patterns:
    count = 0
    for start in range(0, 4**d, 32768):
        ids = np.arange(start, min(start+32768, 4**d), dtype=np.uint32)
        colors = np.empty((len(ids), len(adj)), dtype=np.uint8)
        colors[:, :3] = pat
        colors[:, 3:] = (ids[:, None] >> shift) & 3
        bits = 1 << colors
        seen = np.stack([pop[np.bitwise_or.reduce(bits[:, row], axis=1)]
                         for row in adj], axis=1)
        good = np.flatnonzero(np.all(seen >= need, axis=1))
        count += len(good)
        if witness is None and len(good):
            witness = colors[good[0]].tolist(), seen[good[0]].tolist()
    direct.append(count)
assert direct == J[p, ori].tolist()
print("direct counts:", direct, "witness (colors, open-neighborhood counts):", witness)
if total[p, ori] == 0:
    for label, k, o in (("left", i, 0), ("right", j, ori)):
        print(label, "standalone labeled colorings:", int(solo[k, o]))
        for t, name in enumerate(names):
            print(label, name, "joint masks in xyz order (one hex digit per mask):",
                  " ".join(f"{h:03x}" for h in np.flatnonzero(F[k, o, t])))
```
