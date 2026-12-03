```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import reduce
from operator import or_
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)

# A cuboctahedron vertex is a cube edge, named by its two incident cube faces.
# Cube faces 2i and 2i+1 are opposite. Square 0 is the exposed port.
def cube_edge(f, g):
    return tuple(sorted((f, g)))

sq = []
for f in range(6):
    b, c = [i for i in range(3) if i != f // 2]
    sq.append(tuple(cube_edge(f, g) for g in (2*b, 2*c, 2*b+1, 2*c+1)))
verts = list(sq[0]) + sorted(set().union(*sq) - set(sq[0]))
squares = [tuple(verts.index(v) for v in q) for q in sq]
A = np.empty((4**8, 12), dtype=np.uint8)
A[:, 4:] = (np.arange(4**8)[:, None] >> (2*np.arange(8))) & 3
counts = {}
words = list(product(range(4), repeat=4))
for w in sorted(set(map(canon, words))):
    A[:, :4] = w
    ok = np.ones(len(A), dtype=bool)
    for q in squares[1:]:
        a, b, c, d = (A[:, i] for i in q)
        ok &= (a != b) & (b != c) & (c != d) & (d != a) & ((a == c) | (b == d))
    counts[w] = int(ok.sum())
forbidden = [w for w in words if not counts[canon(w)]]
print("Port word: number of assignments to the eight other cuboctahedron vertices")
print(" ".join("".join(map(str,w))+":"+str(n) for w,n in counts.items()))
print("Nonrainbow is exact:", set(forbidden) == set(permutations(range(4))), flush=True)

L = "019 089 126 167 179 236 345 356 789".split()
R = "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab".split()
faces = [tuple(int(c,16) for c in f) for f in L]
faces += [tuple(int(c,16) + 2*(int(c,16)>=8) for c in f) for f in R]
around = defaultdict(list)
for i, f in enumerate(faces):
    for e in combinations(sorted(f), 2):
        around[e].append(i)
assert len(around) == 34 and all(len(t) <= 2 for t in around.values())
windows = []
for (a,c), ij in sorted(around.items()):
    if len(ij) != 2:
        continue
    b,d = [next(x for x in faces[i] if x not in (a,c)) for i in ij]
    if b != d:
        windows.append(((a,c), frozenset(ij), (a,b,c,d)))
skip = {frozenset(p) for p in combinations([(2,6),(3,5),(4,7)], 2)}
pairs = [(p,q) for p,q in combinations(windows,2)
         if not p[1] & q[1] and frozenset((p[0], q[0])) not in skip]
print("Windows, eligible unseeded pairs:",len(windows),len(pairs), flush=True)

# Bit m represents marking m; on[i] contains exactly the markings including face i.
k = len(faces)-4
full = (1 << (1 << k))-1
on = [(full // ((1 << (1 << i))+1)) << (1 << i) for i in range(k)]
def X(v,c):
    return 1+4*v+c

def test(pair):
    (e,I,h),(f,J,j) = pair
    tri = [t for i,t in enumerate(faces) if i not in I|J]
    nonport = sorted(set(range(15)) - set(h+j))
    N = [set() for _ in range(15)]
    for a,b in around.keys()-{e,f}:
        N[a].add(b)
        N[b].add(a)
    inc = {v:sum(1<<i for i,t in enumerate(tri) if v in t) for v in nonport}
    touch = {v:reduce(or_,(on[i] for i,t in enumerate(tri) if v in t),0) for v in nonport}
    rain = [61+i for i in range(k)]
    good = {v:61+k+v for v in nonport}
    goals = rain + list(good.values())
    with Minisat22() as s:
        for v in range(15):
            s.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                s.add_clause([-X(v,a),-X(v,b)])
            for c in range(1,4):  # first occurrences name the colors
                s.add_clause([-X(v,c)] + [X(i,c-1) for i in range(v)])
        for rim in (h,j):
            for w in forbidden:
                s.add_clause([-X(v,c) for v,c in zip(rim,w)])
        for t,g in zip(tri,rain):
            for a,b in combinations(t,2):
                for c in range(4):
                    s.add_clause([-g,-X(a,c),-X(b,c)])
        for v,g in good.items():
            t = min(len(N[v]),3)
            if t:
                for S in combinations(range(4),t-1):
                    s.add_clause([-g]+[X(u,c) for u in N[v] for c in range(4) if c not in S])

        universal = s.solve(assumptions=goals)
        left = full
        certs = []
        while left:
            m = left.bit_length()-1 if len(certs)%2 == 0 else (left & -left).bit_length()-1
            if not universal:
                req = [g for i,g in enumerate(rain) if m>>i&1]
                req += [g for v,g in good.items() if not (inc[v]&m)]
                if not s.solve(assumptions=req):
                    return certs, [t for i,t in enumerate(tri) if m>>i&1]
                # Strengthening only chooses a witness; it never rejects a marking.
                extra = [g for g in goals if g not in req]
                if len(certs)%2:
                    extra.reverse()
                for g in extra:
                    if s.solve(assumptions=req+[g]):
                        req.append(g)
                assert s.solve(assumptions=req)
            model = set(s.get_model())
            w = tuple(next(c for c in range(4) if X(v,c) in model) for v in range(15))
            assert all(counts[canon(tuple(w[v] for v in rim))] for rim in (h,j))
            cov = full
            for i,t in enumerate(tri):
                if len({w[v] for v in t}) < 3:
                    cov &= ~on[i]
            for v in nonport:
                if len({w[u] for u in N[v]}) < min(len(N[v]),3):
                    cov &= touch[v]
            assert (cov >> m)&1
            if universal:
                assert cov == full
            certs.append(("".join(map(str,w)),(cov & left).bit_count()))
            left &= ~cov
        return certs, None

start = monotonic()
hist = Counter()
by_overlap = Counter()
hard = (0,None)
for idx,pair in enumerate(pairs):
    certs,fail = test(pair)
    name = tuple(p[0] for p in pair)
    if fail is not None:
        print("UNCOVERED: deleted diagonals, marked triangles:",name,fail,flush=True)
        break
    assert sum(n for _,n in certs) == 1<<k
    hist[len(certs)] += 1
    by_overlap[len(set(pair[0][2]) & set(pair[1][2])),len(certs)==1] += 1
    if len(certs)>hard[0]:
        hard=(len(certs),(name,certs))
    if (idx+1)%75 == 0:
        print("Completed",idx+1,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 260:
        print("Time stop after",idx+1,flush=True)
        break
print("Completed placements:",sum(hist.values()),"certified placement-markings:",sum(hist.values())*(1<<k))
print("Cover-size histogram:",sorted(hist.items()))
print("(number of common rim vertices, universal witness exists):",sorted(by_overlap.items()))
print("Largest cover found (diagonals, shell words in vertex order 0..14 and newly covered counts):",hard)
```
