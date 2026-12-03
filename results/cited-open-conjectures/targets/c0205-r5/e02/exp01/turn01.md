```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
import numpy as np
import networkx as nx

# X = 0..3, Y = 4..8. Fix the forward matching i -> 4+i for i=0,1,2.
def choices(n, i, d):
    return [sum(1 << j for j in c)
            for c in combinations([j for j in range(n) if j != i], d)]

X = list(product(*(choices(4, i, 2 if i < 3 else 3) for i in range(4))))
Y = list(product(*(choices(5, j, 2 if j < 3 else 3) for j in range(5))))
# X specifies internal out-neighbors; Y specifies internal in-neighbors.
assert len(X) * len(Y) == 93312

def action(configs, perm):
    idx = {c: i for i, c in enumerate(configs)}
    n = len(perm)
    trans = [sum(1 << perm[j] for j in range(n) if m >> j & 1)
             for m in range(1 << n)]
    image = []
    for c in configs:
        dest = [0] * n
        for j in range(n):
            dest[perm[j]] = trans[c[j]]
        image.append(idx[tuple(dest)])
    return image

group = [(action(X, p + (3,)), action(Y, p + t))
         for p in permutations(range(3)) for t in [(3, 4), (4, 3)]]

# All oriented cuts with exactly two deleted vertices.
cuts = [(p, 511 ^ s ^ p)
        for s in range(512) if s.bit_count() == 2
        for p in range(1, 512) if not (p & s) and (p | s) != 511]
assert len(cuts) == 4536
p, q = np.array([(p, q) for p, q in cuts if not (p & 7 & (q >> 4))],
                dtype=np.uint32).T
px, py, qx, qy = p & 15, p >> 4, q & 15, q >> 4
rect = sum(np.where((py >> j) & 1, qx << (4*j), np.uint32(0))
           for j in range(5))
xok = [np.logical_and.reduce([((px & (1 << i)) == 0) | ((qx & m) == 0)
                              for i, m in enumerate(c)]) for c in X]
yok = [np.logical_and.reduce([((qy & (1 << j)) == 0) | ((py & m) == 0)
                              for j, m in enumerate(c)]) for c in Y]

# Index ALL eight-arc subsets, including non-trees, by their exact margins.
rows = [15 << (4*j) for j in range(5)]
cols = [0x11111 << i for i in range(4)]
buckets = defaultdict(list)
for edges in combinations(range(20), 8):
    h = sum(1 << e for e in edges)
    key = tuple((h & m).bit_count() for m in rows + cols)
    buckets[key].append(h)
assert sum(map(len, buckets.values())) == 125970
buckets = {k: np.array(v, dtype=np.uint32) for k, v in buckets.items()}

def deficit(c, n):
    return tuple(4 - sum(m >> i & 1 for m in c) for i in range(n))

yd = [deficit(c, 5) for c in Y]
xd = [[tuple(d + (i == exc) for i, d in enumerate(deficit(c, 4)))
       for exc in range(4)] for c in X]
pop = np.fromiter((i.bit_count() for i in range(1 << 20)), dtype=np.uint8)
seen = bytearray(len(X) * len(Y))
hist = np.zeros(9, dtype=np.int64)
orbits = Counter()
reduced_sizes = Counter()
total = bad = 0
best = -1
example = None

def independent(ix, iy, h, expected):
    heavy = [(4+j, i) for j in range(5) for i in range(4)
             if h >> (4*j+i) & 1]
    arcs = ([(i, 4+i) for i in range(3)] +
            [(i, v) for i, m in enumerate(X[ix]) for v in range(4) if m >> v & 1] +
            [(4+u, 4+j) for j, m in enumerate(Y[iy]) for u in range(5) if m >> u & 1] +
            heavy)
    g = nx.DiGraph()
    g.add_nodes_from(range(9))
    g.add_edges_from(arcs)
    subsets = [s for d in range(3) for s in combinations(range(9), d)]
    assert len(arcs) == g.number_of_edges() == 32 and len(subsets) == 46
    assert all(nx.is_strongly_connected(g.subgraph(set(g)-set(s))) for s in subsets)
    degrees = [(g.in_degree(i), g.out_degree(i)) for i in range(9)]
    assert all(min(a,b) == 3 and max(a,b) > 3 for a,b in degrees)
    private = {}
    critical = []
    for e in arcs:
        u, v = e
        g.remove_edge(u, v)
        for s in reversed(subsets):
            sub = g.subgraph(set(g)-set(s))
            if nx.is_strongly_connected(sub):
                continue
            assert len(s) == 2 and u not in s and v not in s
            a = nx.descendants(sub, u) | {u}
            b = set(sub) - a
            assert [(i,j) for i,j in arcs if i in a and j in b] == [e]
            critical.append(e)
            if e in heavy:
                private[e] = (sorted(a), s, sorted(b))
            break
        g.add_edge(u, v)
    assert len(private) == expected and len(critical) == 24 + expected
    print("Direct check: 46/46 strong; critical arcs:", len(critical), "/ 32")
    print("Degrees (in,out):", degrees, "arcs:", sorted(arcs))
    print("Heavy private cuts (P,S,Q):", private)

for ix in range(len(X)):
    for iy in range(len(Y)):
        ident = ix * len(Y) + iy
        if seen[ident]:
            continue
        orbit = {gx[ix] * len(Y) + gy[iy] for gx, gy in group}
        for z in orbit:
            seen[z] = 1
        w = len(orbit)
        orbits[w] += 1

        uncovered = set(rect[xok[ix] & yok[iy]].tolist())
        minimal = []
        for f in sorted(uncovered, key=int.bit_count):
            if not any((g & f) == g for g in minimal):
                minimal.append(f)
        assert minimal
        reduced_sizes[len(minimal)] += w
        F = np.array(minimal, dtype=np.uint32)

        # Y total outdegrees are all 4; X total indegrees are 4,4,4,5.
        for c in xd[ix]:
            H = buckets.get(yd[iy] + c)
            if H is None:
                continue
            total += w * len(H)
            a = H[:, None] & F
            strong = np.all(a != 0, axis=1)
            bad += w * (len(H) - int(np.count_nonzero(strong)))
            if not np.any(strong):
                continue
            hstrong, a = H[strong], a[strong]
            # An arc is critical iff a cut has that arc as its singleton hit.
            singles = np.where((a & (a - np.uint32(1))) == 0, a, np.uint32(0))
            witnessed = np.bitwise_or.reduce(singles, axis=1)
            counts = pop[witnessed]
            hist += w * np.bincount(counts, minlength=9)
            j = int(np.argmax(counts))
            if int(counts[j]) > best:
                best = int(counts[j])
                example = (ix, iy, int(hstrong[j]), best)
                if best == 8:
                    print("COUNTEREXAMPLE:", flush=True)
                    independent(*example)

assert all(seen) and sum(k*v for k,v in orbits.items()) == 93312
assert bad + int(hist.sum()) == total
print("Light orbits by orbit size:", dict(sorted(orbits.items())),
      "canonical light graphs:", sum(orbits.values()))
print("Sizes of reduced cut family, min/max:", min(reduced_sizes), max(reduced_sizes))
print("Fixed-matching labeled degree-compatible completions:", total, "not strong:", bad)
print("Strong by number of private heavy arcs (0 through 8):", hist.tolist())
if example is not None and best < 8:
    print("Maximum private heavy arcs:", best, "independent check of a maximizer:")
    independent(*example)
```
