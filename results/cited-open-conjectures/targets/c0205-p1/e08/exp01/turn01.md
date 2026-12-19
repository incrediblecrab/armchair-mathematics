```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial
import networkx as nx
import numpy as np

# Physical labels A=0..4, B=5..9, z=10. In the tree, 11 is the head copy of z.
A, B = tuple(range(5)), tuple(range(5, 10))
R, C = B + (10,), A + (10,)
abit, bbit, full = 31, 31 << 5, 2047
def bits(xs):
    return sum(1 << x for x in xs)

def tree_code(g, v, parent, mark):
    return (v == mark, tuple(sorted(tree_code(g, w, v, mark)
                                    for w in g[v] if w != parent)))

marked, oriented = set(), set()
balanced = 0
for g in nx.nonisomorphic_trees(12):
    color = nx.bipartite.color(g)
    if sum(color.values()) != 6:
        continue
    balanced += 1
    for side in (0, 1):
        tails = [v for v in g if color[v] == side]
        heads = [v for v in g if color[v] != side]
        oriented.add(min(tree_code(g, v, -1, -1) for v in tails))
        for t in tails:
            for h in heads:
                if h not in g[t]:
                    marked.add(tree_code(g, t, -1, h))

def unpack(code):
    ia, ib = iter(A), iter(B)
    edges, generators = [], []
    order = 1
    def visit(key, depth):
        nonlocal order
        mark, children = key
        v = (10 if depth == 0 else 11 if mark else
             next(ia) if depth % 2 else next(ib))
        walk, previous, multiplicity = [v], None, 0
        for child in children:
            sub = visit(child, depth + 1)
            w = sub[0]
            edges.append((v, w) if depth % 2 == 0 else (w, v))
            if previous == child:
                perm = list(range(12))
                for p, q in zip(last, sub, strict=True):
                    perm[p], perm[q] = q, p
                generators.append(tuple(perm))
                multiplicity += 1
            else:
                multiplicity = 1
            order *= multiplicity
            walk.extend(sub)
            previous, last = child, sub
        return walk
    visit(code, 0)
    return [(t, 10 if h == 11 else h) for t, h in edges], generators, order

placements = tuple((u, v) for u, v in combinations(range(25), 2)
                   if u // 5 != v // 5 and u % 5 != v % 5)
pindex = {p: i for i, p in enumerate(placements)}
assert len(placements) == 200
@lru_cache(None)
def action(perm):
    p = [5 * perm[i // 5] + perm[5 + i % 5] - 5 for i in range(25)]
    return tuple(pindex[tuple(sorted((p[u], p[v])))] for u, v in placements)

def forward_reps(gens):
    acts = [action(p) for p in gens]
    if not acts:
        return range(200)
    seen, reps = bytearray(200), []
    for i in range(200):
        if seen[i]:
            continue
        reps.append(i)
        seen[i], stack = 1, [i]
        while stack:
            j = stack.pop()
            for act in acts:
                k = act[j]
                if not seen[k]:
                    seen[k] = 1
                    stack.append(k)
    return reps

# Necessary tests on a sole-crossing partition, relaxing the two unknown
# matrices independently. No completion is discarded for lack of connectivity here.
templates = []
for sep in combinations(range(11), 2):
    rest = full ^ bits(sep)
    x = rest
    while x:
        y = rest ^ x
        xa, yb = x & abit, y & bbit
        if (min(x.bit_count(), y.bit_count()) >= 3 and not (xa and yb)
            and (not yb or x.bit_count() == 3)
            and (not xa or y.bit_count() == 3)):
            # An A-tail or B-head may use at most one forward arc.
            ca = [(bits(C) & ~y & ~(1 << a)).bit_count()
                  if x >> a & 1 else 4 for a in A]
            cb = [(bits(R) & ~x & ~(1 << b)).bit_count()
                  if y >> b & 1 else 4 for b in B]
            fa = bits(i for i, n in enumerate(ca) if n < 3)
            fb = bits(i for i, n in enumerate(cb) if n < 3)
            if (min(ca + cb) >= 2 and fa.bit_count() <= 2 and fb.bit_count() <= 2
                and (not fa or bbit & ~y) and (not fb or abit & ~x)):
                # For a heavy tail in X all its nonheavy arcs must avoid Y.
                lo_r = [max(0, 4 - (bbit & ~y & ~(1 << r)).bit_count())
                        if x >> r & 1 else 0 for r in R]
                lo_c = [max(0, 4 - (abit & ~x & ~(1 << c)).bit_count())
                        if y >> c & 1 else 0 for c in C]
                rect = bits(6*i+j for i,r in enumerate(R) for j,c in enumerate(C)
                            if (x >> r & 1) and (y >> c & 1))
                if rect:
                    templates.append((rect, lo_r + lo_c, fa, fb))
        x = (x - 1) & rest

rect = np.array([t[0] for t in templates], dtype=np.uint64)
lower = np.array([t[1] for t in templates], dtype=np.int8)
need_a = np.array([t[2] for t in templates], dtype=np.uint8)
need_b = np.array([t[3] for t in templates], dtype=np.uint8)
total = Counter()
hist_h, hist_hf = Counter(), Counter()
passed = []
for code in sorted(marked):
    edges, gens, aut = unpack(code)
    reps = forward_reps(gens)
    total['labelled H'] += 14400 // aut
    total['marked H,F orbits'] += len(reps)
    d = [sum(t == r for t,h in edges) for r in R] + [
         sum(h == c for t,h in edges) for c in C]
    if max(d) > 4:
        total['degree rejection H'] += 1
        total['degree rejection H,F'] += len(reps)
        continue
    hbits = bits(6*R.index(t) + C.index(h) for t,h in edges)
    cross = rect & np.uint64(hbits)
    ok = (cross != 0) & ((cross & (cross - np.uint64(1))) == 0)
    ok &= np.all(lower <= np.array(d, dtype=np.int8), axis=1)
    ids = np.flatnonzero(ok)
    m = int(np.bitwise_or.reduce(cross[ids], initial=np.uint64(0))).bit_count()
    hist_h[m] += 1
    if m < 11:
        total['unplaced cut rejection H,F'] += len(reps)
        continue
    total['H needing placed-cut test'] += 1
    cache = {}
    for p in reps:
        u,v = placements[p]
        am, bm = bits((u//5, v//5)), bits((u%5, v%5))
        if (am, bm) not in cache:
            keep = ((need_a[ids] & (31 ^ am)) == 0) & ((need_b[ids] & (31 ^ bm)) == 0)
            cache[am,bm] = int(np.bitwise_or.reduce(cross[ids[keep]],
                                                     initial=np.uint64(0))).bit_count()
        n = cache[am,bm]
        hist_hf[n] += 1
        if n == 11:
            passed.append((sorted(edges), (u,v)))
assert total['labelled H'] == 6**10 * 25 // 36
print("balanced free trees, class-preserving tree orbits, marked loopless tree orbits:",
      balanced, len(oriented), len(marked))
print("partition templates:", len(templates))
print("census:", dict(total))
print("possible heavy edges before placing F (marked H histogram):", sorted(hist_h.items()))
print("possible heavy edges after placing F (remaining H,F histogram):", sorted(hist_hf.items()))
print("orbits still requiring matrix tests:", len(passed), "first two:", passed[:2])
```
