```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
import numpy as np

def templates(n, sizes):
    return list(product(*[
        [sum(1 << j for j in t)
         for t in combinations([j for j in range(n) if j != i], d)]
        for i, d in enumerate(sizes)
    ]))

# A[i] encodes internal heads of i; B[j] encodes internal tails into 4+j.
A = templates(4, (2, 2, 2, 3))
B = templates(5, (2, 2, 2, 3, 3))
matching = [(i, 4+i) for i in range(3)]
EA = [matching + [(i, j) for i in range(4) for j in range(4) if t[i] >> j & 1]
      for t in A]
EB = [[(4+i, 4+j) for j in range(5) for i in range(5) if t[j] >> i & 1]
      for t in B]
assert len(A) * len(B) == 93312

V = 511
deletions = [sum(1 << i for i in s) for d in range(3) for s in combinations(range(9), d)]
cuts = []
for s in deletions:
    r = V ^ s
    u = (r-1) & r
    while u:
        cuts.append((u, r ^ u))
        u = (u-1) & r
assert (len(deletions), len(cuts)) == (46, 7332)

U, W = np.asarray(cuts, dtype=np.uint16).T
avoid = {}
for i in range(9):
    for j in range(9):
        if i != j:
            good = ((U & (1 << i)) == 0) | ((W & (1 << j)) == 0)
            avoid[i, j] = int.from_bytes(np.packbits(good, bitorder="little").tobytes(), "little")

def light_free(edges):
    z = (1 << len(cuts)) - 1
    for e in edges:
        z &= avoid[e]
    return z

freeA = list(map(light_free, EA))
freeB = list(map(light_free, EB))
# Heavy bit 4*b+a represents 4+b -> a.
cross = [sum((w & 15) << (4*b) for b in range(5) if u & (16 << b)) for u, w in cuts]

def cut_clutter(bits):
    masks = set()
    while bits:
        t = bits & -bits
        m = cross[t.bit_length()-1]
        if m == 0:
            return [0]
        masks.add(m)
        bits ^= t
    mins = []
    for m in sorted(masks, key=int.bit_count):
        if not any((p & m) == p for p in mins):
            mins.append(m)
    return mins

# Degree-index every eight-element subset; impose no tree-shape restriction.
groups = defaultdict(list)
for t in combinations([1 << i for i in range(20)], 8):
    h = sum(t)
    rows = tuple(((h >> (4*b)) & 15).bit_count() for b in range(5))
    cols = tuple((h & (0x11111 << a)).bit_count() for a in range(4))
    groups[rows, cols].append(h)
groups = {k: np.asarray(v, dtype=np.uint32) for k, v in groups.items()}
assert sum(map(len, groups.values())) == 125970
rowneed = [tuple(4-sum((m >> b) & 1 for m in t) for b in range(5)) for t in B]
colbase = [tuple(4-sum((m >> a) & 1 for m in t) for a in range(4)) for t in A]

@lru_cache(None)
def candidates(rows, base):
    parts = []
    for extra in range(4):
        cols = tuple(v + (a == extra) for a, v in enumerate(base))
        if (rows, cols) in groups:
            parts.append(groups[rows, cols])
    return np.concatenate(parts) if parts else np.empty(0, dtype=np.uint32)

# Orbit weights restore counts for all labeled templates with this fixed matching.
def action(ts, p, index):
    move = [sum(1 << p[j] for j in range(len(p)) if m >> j & 1)
            for m in range(1 << len(p))]
    out = []
    for t in ts:
        image = [0]*len(p)
        for i, m in enumerate(t):
            image[p[i]] = move[m]
        out.append(index[tuple(image)])
    return out

ia = {t:i for i,t in enumerate(A)}
ib = {t:i for i,t in enumerate(B)}
actions = [(action(A, p+(3,), ia), action(B, p+q, ib))
           for p in permutations(range(3)) for q in [(3,4), (4,3)]]

pc = np.fromiter((i.bit_count() for i in range(1 << 20)), dtype=np.uint8, count=1 << 20)
seen = bytearray(len(A)*len(B))
hist = np.zeros(9, dtype=np.int64)
clutter_sizes = Counter()
orbits = empty_cut = degree_sets = strong_templates = 0
best = -1
example = None
one = np.uint32(1)
zero = np.uint32(0)

for i in range(len(A)):
    for j in range(len(B)):
        if seen[i*len(B)+j]:
            continue
        orbit = {pa[i]*len(B)+pb[j] for pa, pb in actions}
        assert not any(seen[z] for z in orbit)
        for z in orbit:
            seen[z] = 1
        weight = len(orbit)
        orbits += 1
        hs = candidates(rowneed[j], colbase[i])
        degree_sets += weight*len(hs)
        mins = cut_clutter(freeA[i] & freeB[j])
        if mins == [0]:
            empty_cut += weight
            continue
        clutter_sizes[len(mins)] += weight
        if not len(hs):
            continue
        hit = np.ones(len(hs), dtype=bool)
        private = np.zeros(len(hs), dtype=np.uint32)
        for m in mins:
            intersection = hs & np.uint32(m)
            hit &= intersection != 0
            singleton = (intersection & (intersection-one)) == 0
            private |= np.where(singleton, intersection, zero)
        ids = np.flatnonzero(hit)
        if len(ids):
            strong_templates += weight
            counts = pc[private[ids]]
            hist += weight*np.bincount(counts, minlength=9)
            local = int(counts.max())
            if local > best:
                best = local
                example = (i, j, int(hs[ids[counts.argmax()]]))

assert all(seen) and empty_cut + sum(clutter_sizes.values()) == 93312
print("labeled light templates, symmetry orbits:", len(seen), orbits)
print("templates with an empty crossing mask:", empty_cut)
print("nonempty-clutter sizes (number of minimal masks: labeled templates):", sorted(clutter_sizes.items()))
print("degree-compatible completions:", degree_sets)
print("templates with a strongly 3-connected completion:", strong_templates)
print("strongly 3-connected completions:", int(hist.sum()))
print("histogram by number of individually critical heavy arcs (0 through 8):", hist.tolist())
print("degree-compatible minimal eight-element hitting sets:", int(hist[8]))

if example is not None:
    i, j, h = example
    heavy = [(4+b, a) for b in range(5) for a in range(4) if h >> (4*b+a) & 1]
    edges = sorted(EA[i] + EB[j] + heavy)
    deg = [(sum(y == v for x,y in edges), sum(x == v for x,y in edges)) for v in range(9)]
    assert len(edges) == len(set(edges)) == 32
    assert sorted(deg[:4]) == [(4,3)]*3 + [(5,3)] and deg[4:] == [(3,4)]*5

    # Independent check on the extremal example: go back to all original cuts.
    witnesses = {}
    for u, w in cuts:
        crossings = [e for e in edges if (u >> e[0] & 1) and (w >> e[1] & 1)]
        assert crossings
        if len(crossings) == 1:
            witnesses.setdefault(crossings[0], (u, V ^ u ^ w, w))
    assert all(e in witnesses for e in EA[i] + EB[j])
    assert sum(e in witnesses for e in heavy) == best
    print("maximum critical heavy arcs, independently checked on a completion:", best)
    if best == 8:
        print("COUNTEREXAMPLE arcs:", edges)
        print("degrees (in,out), vertices 0..8:", deg)
        print("private cuts per arc (U,S,W; vertex v is bit v):", sorted(witnesses.items()))
        E = set(edges)
        for s in deletions:
            live = [v for v in range(9) if not (s >> v & 1)]
            root = live[0]
            trees = []
            for rev in (False, True):
                queue = [root]
                reached = {root}
                tree = []
                for x in queue:
                    for y in live:
                        e = (y,x) if rev else (x,y)
                        if y not in reached and e in E:
                            queue.append(y)
                            reached.add(y)
                            tree.append(e)
                assert reached == set(live)
                trees.append(tree)
            print("deleted mask, root, outward tree, inward tree:", s, root, *trees)
```
