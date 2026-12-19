```python
from itertools import product, permutations, accumulate
from collections import defaultdict, Counter
import networkx as nx

# Rim 0,...,8,0; the two length-7 paths are 0,...,7 and 9,...,15,8.
E = ([(i, (i+1) % 9) for i in range(9)] +
     [(0, 9), (7, 9), (15, 8)] + [(i, i+1) for i in range(9, 15)])
edge_masks = [(1 << a) | (1 << b) for a, b in E]
ind = [m for m in range(1 << 16) if all(m & e != e for e in edge_masks)]
alpha = max(map(int.bit_count, ind))
rim4 = [m for m in ind if m < 512 and m.bit_count() == 4]
assert alpha == 7 and len(rim4) == 9

def trace(m, p):
    return sum(((m >> v) & 1) << j for j, v in enumerate(p))

def orbit(g):
    return {t[i:] + t[:i] for t in (g, g[::-1]) for i in range(4)}

gaps = [g for g in product(range(1, 7), repeat=4) if sum(g) == 9]
marks, tables, rim_masks, offsets = {}, {}, [], []
for i, g in enumerate(gaps):
    base = (0, *accumulate(g[:3]))
    rm = sum(1 << t for t in {trace(m, base) for m in rim4})
    rim_masks.append(rm)
    for s in range(9):
        p = tuple((v+s) % 9 for v in base)
        marks[i, s] = p
        P = [-1]*16
        for m in ind:
            t = trace(m, p)
            P[t] = max(P[t], m.bit_count())
        tables[i, s] = P
        full = sum(1 << t for t in range(16) if P[t] == alpha)
        assert full & rm == rm
        if 8 not in p:
            assert full == rm
    offsets.append(next(s for s in range(9) if 8 not in marks[i, s]))

# Thus the rim masks are both a lower envelope over offsets and attainable.
# Reflections of the block are covered: v -> 7-v mod 9 fixes 8 and swaps 0,7.
F = [(0,1,3,2), (0,1,5,4), (1,3,7,5),
     (3,2,6,7), (2,0,4,6), (4,5,7,6)]
def edge(a, b):
    return tuple(sorted((a, b)))
EF = [[edge(p[j], p[(j+1)%4]) for j in range(4)] for p in F]
eid = {e:i for i,e in enumerate(sorted(set().union(*map(set, EF))))}
lab = [tuple(min(v, 9-v) for v in g) for g in gaps]
tr = [[trace(x, p) for x in range(256)] for p in F]
allow, ones, twos, deps, idx = [], [], [], [], []
seen = {}
for f, es in enumerate(EF):
    allow.append([sum(1 << x for x,t in enumerate(tr[f]) if rm >> t & 1)
                  for rm in rim_masks])
    for val, dest in [(1, ones), (2, twos)]:
        dest.append([sum(1 << eid[e] for j,e in enumerate(es) if l[j] == val)
                     for l in lab])
    shared = [(j, seen[e]) for j,e in enumerate(es) if e in seen]
    deps.append([src for j,src in shared])
    lookup = defaultdict(list)
    for i,g in enumerate(gaps):
        if f or g == min(orbit(g)):
            lookup[tuple(lab[i][j] for j,src in shared)].append(i)
    idx.append(lookup)
    for j,e in enumerate(es):
        seen.setdefault(e, (f,j))

# Global odd-girth test. On a shared edge both rims must offer the same
# two parity lengths {d,9-d}. Every block excursion can be replaced by a
# no-longer rim walk of the same parity: otherwise the complementary rim
# arc closes an odd walk shorter than 9 inside one block.
# A short odd walk therefore yields a short odd weighted simple cycle on
# the cube, or a parallel-edge cycle. Parallel-edge odd cycles cost 9;
# each cube 4-cycle is a face and its choices are walks in that same C9.
# The only remaining possibility is a 6-cycle of lengths 1,1,1,1,1,2.
hexes = set()
for p in permutations(range(8), 6):
    if p[0] != min(p) or p[1] > p[-1]:
        continue
    es = [edge(p[j], p[(j+1)%6]) for j in range(6)]
    if all(e in eid for e in es):
        hexes.add(sum(1 << eid[e] for e in es))
assert len(hexes) == 16
bad_two = [0]*4096
for o in range(4096):
    for h in hexes:
        missing = h & ~o
        if missing.bit_count() == 1:
            bad_two[o] |= missing

regular = [sorted(g) == [2,2,2,3] for g in gaps]
counts, hist = Counter(), Counter()
chosen = []
best = [257, None]
def search(f, joint, o, t, mult, other):
    if f == 6:
        counts["edge-compatible"] += mult
        if bad_two[o] & t:
            counts["globally short odd cycle"] += mult
            return
        if not other:
            counts["admissible, all faces regular (skipped)"] += mult
            assert joint
            return
        counts["admissible, tested"] += mult
        n = joint.bit_count()
        hist[n] += mult
        if n < best[0]:
            best[:] = n, tuple(chosen)
        return
    key = tuple(lab[chosen[a]][b] for a,b in deps[f])
    for i in idx[f].get(key, ()):
        chosen.append(i)
        search(f+1, joint & allow[f][i], o | ones[f][i], t | twos[f][i],
               mult if f else len(orbit(gaps[i])), other or not regular[i])
        chosen.pop()

search(0, (1 << 256)-1, 0, 0, 1, False)
print("block alpha, number of maximum independent sets, rim maxima:",
      alpha, sum(m.bit_count() == alpha for m in ind), len(rim4))
print("ordered gap types, first-face dihedral representatives, exact offset tables:",
      len(gaps), len(idx[0][()]), len(tables))
print("labeled gap counts (not counting block offsets):", dict(counts))
print("histogram: simultaneous rim-maximum traces -> admissible tested gap tuples:",
      sorted(hist.items()))

n, assignment = best
if assignment is not None:
    H = nx.Graph()
    fresh = 8
    Ps = []
    print("minimum joint traces:", n, "cube faces:", F)
    for f,i in enumerate(assignment):
        s = offsets[i]
        p = marks[i,s]
        vertex = dict(zip(p, F[f]))
        for v in range(16):
            if v not in vertex:
                vertex[v] = fresh
                fresh += 1
        H.add_edges_from((vertex[a], vertex[b]) for a,b in E)
        Ps.append(tables[i,s])
        print("face", f, "gaps", gaps[i], "marks", p, "P[0..15]", Ps[-1])
    D = nx.Graph()
    for a,b in H.edges:
        for j in (0,1):
            D.add_edge((a,j), (b,1-j))
    og = min(nx.shortest_path_length(D, (v,0), (v,1)) for v in H)
    planar = nx.check_planarity(H)[0]
    scores = {}
    for x in range(256):
        vals = [Ps[f][tr[f][x]] for f in range(6)]
        if min(vals) >= 0:
            scores[x] = sum(vals)
    M = max(scores.values())
    assert planar and og == 9 and (M == 42) == bool(n)
    print("explicit quotient: order, size, planar, odd girth:",
          H.number_of_nodes(), H.number_of_edges(), planar, og)
    print("W, M, 3W-7M, maximizing corner masks:",
          96, M, 288-7*M, [x for x,v in scores.items() if v == M])
```
