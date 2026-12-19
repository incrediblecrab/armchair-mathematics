```python
from collections import Counter, deque
from functools import cache
from hashlib import sha256
from itertools import combinations
from struct import pack
import numpy as np

n = 15
chords = [(a, b) for a in range(n) for b in range(a + 2, n)
          if (a, b) != (0, n - 1)]
bit = {e: 1 << i for i, e in enumerate(chords)}
ear = bit[0, 2]
ears = sum(bit[a, b] for a, b in chords if b - a in (2, 13))

@cache
def triang(a, b):
    if b - a <= 2:
        return (0,)
    out = []
    for c in range(a + 1, b):
        sides = bit.get((a, c), 0) | bit.get((c, b), 0)
        out.extend(sides | x | y for x in triang(a, c) for y in triang(c, b))
    return tuple(out)

rest = set(triang(0, 14))
triang.cache_clear()
assert len(rest) == 742900 and all(x.bit_count() == 12 for x in rest)
rb = [bit[tuple(sorted(((a + 1) % n, (b + 1) % n)))] for a, b in chords]
tabs = []
for off in range(0, len(rb), 8):
    tab = [0] * 256
    for v in range(1, 256):
        low = v & -v
        h = off + low.bit_length() - 1
        tab[v] = tab[v ^ low] | (rb[h] if h < len(rb) else 0)
    tabs.append((off, tab))

def rotate(x):
    return sum(t[(x >> off) & 255] for off, t in tabs)

orbs = []
while rest:
    a = rest.pop()
    row = [a]
    x = rotate(a)
    while x != a:
        rest.remove(x)
        row.append(x)
        x = rotate(x)
    h = row.index(min(row))
    orbs.append(tuple(row[h:] + row[:h]))
del rest
orbs.sort(key=lambda r: r[0])
N = len(orbs)
assert N == 49536
assert orbs[0][0] == sum(bit[0, b] for b in range(2, 14))
q = np.array([sum(bool(x & ear) for x in r) for r in orbs], dtype=np.int16)
assert all(15 * int(y) == len(r) * (r[0] & ears).bit_count()
           for r, y in zip(orbs, q))
assert q.sum() == 208012

# A short orbit is expanded to 15 positions with nonadjacent duplicate
# vertices. This preserves clique numbers, including in two-orbit blocks.
g = [sum(1 << t for t in range(15)
         if r[t % len(r)] != r[0] and r[t % len(r)] & r[0]) for r in orbs]
types = sorted(set(g))
typeid = {v: i for i, v in enumerate(types)}
ty = np.array([typeid[v] for v in g], dtype=np.intp)
lo64 = (1 << 64) - 1
lo = np.fromiter((r[t % len(r)] & lo64 for r in orbs for t in range(15)),
                 dtype=np.uint64, count=N*15).reshape(N, 15)
hi = np.fromiter((r[t % len(r)] >> 64 for r in orbs for t in range(15)),
                 dtype=np.uint64, count=N*15).reshape(N, 15)

full = (1 << 15) - 1
xs = np.arange(full + 1, dtype=np.int32)
def sh(x, t):
    return ((x << t) & full) | (x >> (15 - t))

neckmin = np.minimum.reduce([sh(xs, t) for t in range(15)])
neck = xs[neckmin == xs]
rev = np.zeros_like(xs)
for t in range(15):
    rev |= ((xs >> t) & 1) << ((-t) % 15)
brace, bc = np.unique(np.minimum(neckmin, neckmin[rev]), return_inverse=True)
pop = np.array([i.bit_count() for i in range(full + 1)], dtype=np.uint8)

# W[a,S] is the exact clique number on a subset of a single orbit.
W = np.zeros((len(types), full + 1), dtype=np.uint8)
for a, ga in enumerate(types):
    w = W[a]
    for t in range(15):
        z = 1 << t
        w[z:2*z] = np.maximum(w[:z], 1 + w[xs[:z] & sh(ga, t)])
single = W[ty, full].astype(np.int16)
defect = single - q
assert defect.min() >= 0
mark = defect > 0
print("lengths", dict(Counter(map(len, orbs))), "marked", int(mark.sum()),
      "defects", sorted(Counter(map(int, defect)).items()), flush=True)

# D is the set of B positions intersecting A[0]. For a clique C in A,
# the allowed B positions are exactly the intersection of D+t over t in C.
# Translate C to one necklace representative. D itself can be rotated or
# reversed by graph isomorphisms; reversal also accounts for swapping A,B.
H = np.empty((len(types), len(types), len(brace)), dtype=np.uint8)
rotD = [sh(brace, t) for t in range(15)]
for a in range(len(types)):
    cs = neck[W[a, neck] == pop[neck]]
    common = np.full((len(cs), len(brace)), full, dtype=np.int32)
    for h, c in enumerate(map(int, cs)):
        while c:
            v = c & -c
            common[h] &= rotD[v.bit_length() - 1]
            c ^= v
    for b in range(a, len(types)):
        H[a, b] = H[b, a] = np.max(pop[cs, None] + W[b, common], axis=0)

ids = np.arange(N, dtype=np.intp)
def pairmax(i, js):
    d = ((lo[i, 0] & lo[js]) | (hi[i, 0] & hi[js])) != 0
    code = np.packbits(d, axis=1, bitorder="little").view("<u2").ravel()
    return H[ty[i], ty[js], bc[code]].astype(np.int16)

def tight(i, js):
    return (js != i) & (pairmax(i, js) == q[i] + q[js])

# Independent replay, on the actual distinct triangulations and using only
# integer mask AND. Any clique using the first orbit can be rotated to
# contain its first mask; a clique using only the second can be too.
def witness(a, b, bound):
    row = a + b
    adj = [sum(1 << j for j in range(i + 1, len(row)) if x & row[j])
           for i, x in enumerate(row)]
    def find(p, k):
        while p.bit_count() >= k:
            v = p & -p
            if k == 1:
                return v
            p ^= v
            tail = find(p & adj[v.bit_length() - 1], k - 1)
            if tail:
                return tail | v
        return 0
    for anchor in ((0, len(a)) if b else (0,)):
        tail = find(adj[anchor], bound)
        if tail:
            return tail | (1 << anchor)
    return 0

def obstruction(i):
    others = ids[ids != i]
    excess = pairmax(i, others) - q[i] - q[others]
    assert mark[i] and excess.min() > 0
    digest = sha256()
    for j in map(int, others):
        s = int(q[i] + q[j])
        w = witness(orbs[i], orbs[j], s)
        assert w.bit_count() == s + 1
        row = orbs[i] + orbs[j]
        selected = [x for t, x in enumerate(row) if w >> t & 1]
        assert all(x & y for x, y in combinations(selected, 2))
        digest.update(pack("<I", w))
    print("ISOLATED MARK", i, "rep", hex(orbs[i][0]), "q", int(q[i]),
          "omega", int(single[i]), "pair excess", sorted(Counter(map(int, excess)).items()),
          "witness digest in ascending partner order", digest.hexdigest(), flush=True)

def experiment():
    fanpartners = ids[tight(0, ids)]
    print("fan q,omega,partners", int(q[0]), int(single[0]), len(fanpartners),
          "first partner ids", fanpartners[:12].tolist(), flush=True)
    if mark[0] and not len(fanpartners):
        obstruction(0)
        return

    score = np.zeros(N, dtype=np.int16)
    for k in range(64):
        score += tight((137 + 1217*k) % N, ids)
    order = np.array(sorted(range(N), key=lambda i: (
        not mark[i], i != 0, int(score[i]), -int(defect[i]), int(q[i]), i
    )), dtype=np.intp)
    mate = np.full(N, -1, dtype=np.int32)
    for p, ix in enumerate(order):
        i = int(ix)
        if not mark[i]:
            break
        if mate[i] >= 0:
            continue
        start, step = p + 1, 32
        while start < N:
            js = order[start:start+step]
            js = js[mate[js] < 0]
            good = js[tight(i, js)] if len(js) else js
            if len(good):
                j = int(good[0])
                mate[i], mate[j] = j, i
                break
            start += step
            step = min(4096, step * 4)
    stuck = order[mark[order] & (mate[order] < 0)]
    print("greedy unmatched marks", len(stuck), "first", stuck[:16].tolist(), flush=True)

    def repair(root):
        import networkx as nx
        queue = deque([(root,)])
        seen = {root}
        for _ in range(256):
            if not queue:
                break
            path = queue.popleft()
            v = path[-1]
            good = ids[tight(v, ids)]
            if not len(good) and v == root:
                return -1
            used = set(path)
            terminals = good[(mate[good] < 0) | ~mark[mate[good]]]
            for j in map(int, terminals):
                h = int(mate[j])
                if j in used or h in used:
                    continue
                route = path + (j,) + ((h,) if h >= 0 else ())
                graph = nx.Graph()
                graph.add_weighted_edges_from(
                    (a, b, int(mark[a]) + int(mark[b])) for a, b in zip(route, route[1:]))
                edges = nx.max_weight_matching(graph)
                for a in route:
                    mate[a] = -1
                for a, b in edges:
                    mate[a], mate[b] = b, a
                assert all(not mark[a] or mate[a] >= 0 for a in route)
                return 1
            for j in map(int, good):
                h = int(mate[j])
                if h >= 0 and h not in seen and j not in used and h not in used:
                    seen.add(h)
                    queue.append(path + (j, h))
        return 0

    repairs = 0
    for i in map(int, stuck):
        if mate[i] < 0:
            result = repair(i)
            if result == -1:
                obstruction(i)
                return
            repairs += result
    missing = ids[mark & (mate < 0)]
    if len(missing):
        print("INCOMPLETE", len(missing), "unmatched marks; first id,rep,degree",
              [(int(i), hex(orbs[i][0]), int(tight(i, ids).sum())) for i in missing[:12]],
              flush=True)
        return

    pairs = [(i, int(j)) for i, j in enumerate(mate) if j > i]
    alone = [int(i) for i in ids[mate < 0]]
    assert sorted(alone + [v for edge in pairs for v in edge]) == list(range(N))
    hs, hp, kinds = Counter(), Counter(), Counter()
    digest = sha256()
    for i in alone:
        s = int(q[i])
        assert not witness(orbs[i], (), s)
        hs[s] += 1
    for i, j in pairs:
        s = int(q[i] + q[j])
        assert not witness(orbs[i], orbs[j], s)
        hp[s] += 1
        kinds[int(mark[i]) + int(mark[j])] += 1
        digest.update(pack("<HH", i, j))
    ss, sp = (sum(k*v for k, v in h.items()) for h in (hs, hp))
    assert ss + sp == 208012
    print("VERIFIED", len(alone), "singletons", len(pairs), "pairs", repairs, "repairs")
    print("singleton maxima", sorted(hs.items()), "pair maxima", sorted(hp.items()))
    print("pairs by marked endpoints", sorted(kinds.items()), "fan mate", int(mate[0]))
    print("bound", ss, "+", sp, "=", ss + sp, "pair SHA256", digest.hexdigest())

experiment()
```
