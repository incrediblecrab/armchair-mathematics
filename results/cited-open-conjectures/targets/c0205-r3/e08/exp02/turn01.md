```python
from itertools import combinations, product
from collections import defaultdict, Counter
from math import comb
from shutil import which

p = (0, 2, 1, 4, 3, 6, 5)
def image(m, perm):
    return sum(1 << perm[i] for i in range(7) if m >> i & 1)
pm = [image(m, p) for m in range(128)]
halves = defaultdict(list)
choices = [[sum(1 << j for j in c)
            for c in combinations([j for j in range(7) if i != j], d)]
           for i, d in ((1, 2), (3, 3), (5, 3))]
for r0, (a, b, c) in product((6, 24, 96), product(*choices)):
    rows = (r0, a, pm[a], b, pm[b], c, pm[c])
    deficit = tuple(4 - sum((r >> j) & 1 for r in rows) for j in range(7))
    if min(deficit) >= 0:
        halves[deficit].append(rows)

edges = [(i, j) for i in range(7) for j in range(7)
         if (i, j) < (p[i], p[j])]
assert len(edges) == 24
def heavy(ids):
    return tuple(e for k in ids for e in (edges[k], (p[edges[k][0]], p[edges[k][1]])))
def forest(es):
    par = list(range(14))
    def root(i):
        while i != par[i]:
            i = par[i]
        return i
    for i, j in es:
        u, v = root(i + 7), root(j)
        if u == v:
            return False
        par[u] = v
    return True
def margins(es):
    return (tuple(sum(j == v for i, j in es) for v in range(7)),
            tuple(sum(i == v for i, j in es) for v in range(7)))

# Relabel the two unmatched pairs independently in each class; the
# matched pair must be flipped on both sides or neither. Also allow
# transposition of the heavy matrix (whole-digraph reversal + class swap).
def perms():
    for s, t, u, v in product(range(2), repeat=4):
        x, y = ((3, 5) if not v else (5, 3))
        yield (0, 1+s, 2-s, x+t, x+1-t, y+u, y+1-u)
lookup = {e:k for k in range(24) for e in heavy([k])}
maps = set()
for pa, pb in product(perms(), perms()):
    if pa[1] == pb[1]:
        for trans in (False, True):
            maps.add(tuple(lookup[(pa[j], pb[i]) if trans else (pb[i], pa[j])]
                           for i, j in edges))

seen = set()
classes = Counter()
labeled = Counter()
sizes = Counter()
jobs = []
for ids in combinations(range(24), 5):
    if ids in seen:
        continue
    orbit = {tuple(sorted(g[k] for k in ids)) for g in maps}
    seen.update(orbit)
    w = len(orbit)
    es = heavy(ids)
    da, db = margins(es)
    nA, nB = len(halves.get(da, ())), len(halves.get(db, ()))
    key = (bool(nA*nB), forest(es))
    classes[key] += 1
    labeled[key] += w
    if all(key):
        jobs.append((ids, w, da, db, nA, nB))
        sizes[w] += 1
assert len(seen) == comb(24, 5)
print("halfgraphs by themselves:", sum(map(len, halves.values())), "margin vectors:", len(halves))
print("group size on heavy orbits:", len(maps))
print("(degree-realizable,forest): [representatives,labeled]",
      {k:(classes[k], labeled[k]) for k in sorted(classes)})
print("forest jobs by orbit size:", dict(sorted(sizes.items())))
print("degree-compatible forest completions: unweighted jobs", sum(a*b for _,_,_,_,a,b in jobs),
      "labeled", sum(w*a*b for _,w,_,_,a,b in jobs))
print("largest job:", max(a*b for _,_,_,_,a,b in jobs),
      "halfgraphs per side at most:", max(max(a,b) for _,_,_,_,a,b in jobs))
print("available compiler:", which("c++") or which("g++") or which("clang++"))

# Direct definition-based check on deterministic completions spread over jobs.
F = (1 << 14)-1
deleted = [sum(1 << i for i in s) for t in range(3) for s in combinations(range(14), t)]
assert len(deleted) == 106
def adj(ha, hb, es):
    out = list(ha) + [sum(((hb[j] >> i) & 1) << (7+j) for j in range(7)) for i in range(7)]
    for i in range(3):
        out[i] |= 1 << (7+i)
    for i,j in es:
        out[7+i] |= 1 << j
    return out
def reach(out, start, live):
    todo = vis = start
    while todo:
        b = todo & -todo
        todo ^= b
        add = out[b.bit_length()-1] & live & ~vis
        vis |= add
        todo |= add
    return vis
def direct(out, es):
    rev = [sum(((r >> j) & 1) << i for i,r in enumerate(out)) for j in range(14)]
    for s in deleted:
        live = F ^ s
        start = live & -live
        if reach(out,start,live) != live or reach(rev,start,live) != live:
            return None
    critical = []
    for i,j in es:
        row = 7+i
        out[row] ^= 1 << j
        for s in deleted:
            if s & ((1 << row) | (1 << j)):
                continue
            u = reach(out,1 << row,F ^ s)
            if not (u >> j & 1):
                critical.append((row,j,s,u))
                break
        out[row] ^= 1 << j
    return critical
hist = Counter()
best = -1
for idx, (ids,w,da,db,a,b) in enumerate(jobs):
    es = heavy(ids)
    out = adj(halves[da][(idx*71)%a], halves[db][(idx*97)%b], es)
    crit = direct(out, es)
    k = -1 if crit is None else len(crit)//2
    if crit is not None:
        assert len(crit) % 2 == 0
    hist[k] += 1
    if k > best:
        best = k
        example = (out, crit)
print("one completion per representative (-1 means not strong):", dict(sorted(hist.items())))
if best >= 0:
    print("best observed: rows, (tail,head,S-mask,tail-shore-mask)", example)
```
