```python
from collections import Counter, deque
from itertools import combinations
from base64 import b85encode
from zlib import compress
from pysat.solvers import Minisat22

# A disk starts at its outer C4. Each ear splits one bounded face;
# three ears give four bounded faces. The integer on a region counts
# its eventual 9-faces. Enumerate in the fixed embedding.
rim = (0, 1, 2, 3)
seen = set()
counts = Counter()
outcomes = Counter()
exceptions = bytearray()

def edges(c):
    return zip(c, c[1:] + c[:1])

def possible(d, r):
    # The r-1 future ears contribute at least r-1 internal edges.
    return (d % 2 == r % 2 and
            (9 if r % 2 else 4) <= d <= 9*r - 2*(r-1))

def map_key(inner):
    # Root at every oriented outer dart, including the mirror image.
    fs = [rim[::-1], *inner]
    best = None
    for flip in range(2):
        faces = [f[::-1] if flip else f for f in fs]
        dart = {(u,v): (j,i) for j,f in enumerate(faces)
                for i,(u,v) in enumerate(edges(f))}
        assert len(dart) == 40
        for start in range(4):
            todo = [(0,start)]
            visited = {0}
            names = {}
            rows = []
            for j,i in todo:
                f = faces[j][i:] + faces[j][:i]
                rows.append(tuple(names.setdefault(v,len(names)) for v in f))
                for u,v in edges(f):
                    h,t = dart[v,u]
                    if h not in visited:
                        visited.add(h)
                        todo.append((h,t))
            assert len(rows) == 5
            key = tuple(rows)
            if best is None or key < best:
                best = key
    return best

def odd_girth_ok(adj):
    # In the parity double cover, reject paths of length <=7 from
    # (v,0) to (v,1). Every rejected odd walk contains a short odd cycle.
    for v in range(len(adj)):
        q = deque([(v,0,0)])
        reached = {(v,0)}
        while q:
            u,p,d = q.popleft()
            if d == 7:
                continue
            for w in adj[u]:
                t = 1-p
                if w == v and t:
                    return False
                if (w,t) not in reached:
                    reached.add((w,t))
                    q.append((w,t,d+1))
    return True

def var(v,c):
    return 7*v+c+1

vertex_clauses = []
for v in range(17):
    vs = [var(v,c) for c in range(7)]
    vertex_clauses.extend(list(s) for s in combinations(vs,5))
    vertex_clauses.extend([-i for i in s] for s in combinations(vs,4))

# The whole C4 projection in units of 1/7 is the triangle with these
# three vertices. A SAT witness certifies membership in the exact LP
# projection by giving seven independent sets, each of mass 1/7.
patterns = [
    (7,56,7,56),     # diagonal masses (3,3)/7
    (7,112,11,112),  # (2,3)/7
    (7,56,7,88),     # (3,2)/7
]

def inspect(regions,n,E):
    counts["completed ear histories"] += 1
    assert n == 17 and len(E) == 20
    key = map_key([f for f,r in regions])
    if key in seen:
        return
    seen.add(key)
    adj = [[] for _ in range(n)]
    for u,v in E:
        adj[u].append(v)
        adj[v].append(u)
    if not odd_girth_ok(adj):
        counts["maps rejected by odd girth"] += 1
        return
    counts["admissible disk maps modulo outer dihedral action"] += 1
    clauses = vertex_clauses + [[-var(u,c),-var(v,c)]
                                for u,v in E for c in range(7)]
    miss = 0
    with Minisat22(bootstrap_with=clauses) as sat:
        for i,p in enumerate(patterns):
            fixed = [var(v,c) for v,m in enumerate(p)
                     for c in range(7) if m >> c & 1]
            if not sat.solve(assumptions=fixed):
                miss |= 1 << i
                continue
            positive = {x for x in sat.get_model() if x > 0}
            masks = [sum(1 << c for c in range(7) if var(v,c) in positive)
                     for v in range(n)]
            assert tuple(masks[:4]) == p
            assert all(m.bit_count() == 3 for m in masks)
            assert all(not (masks[u] & masks[v]) for u,v in E)
    outcomes[miss] += 1
    if miss:
        bits = sum(1 << (v*(v-1)//2+u) for u,v in E)
        exceptions.extend(bytes([miss]) + bits.to_bytes(17,"little"))

def enumerate_disks(regions,n,E):
    h = next((i for i,(_,r) in enumerate(regions) if r > 1),None)
    if h is None:
        inspect(regions,n,E)
        return
    f,r = regions[h]
    d = len(f)
    budget = (9*r-d)//2
    for i,j in combinations(range(d),2):
        u,v = f[i],f[j]
        arc = j-i
        for s in range(1,r):
            for length in range(1,min(budget-(r-2),18-n)+1):
                if not (possible(arc+length,s) and
                        possible(d-arc+length,r-s)):
                    continue
                if length == 1 and tuple(sorted((u,v))) in E:
                    continue
                middle = tuple(range(n,n+length-1))
                path = (u,)+middle+(v,)
                newE = E | {tuple(sorted(e)) for e in zip(path,path[1:])}
                f1 = f[i:j+1]+middle[::-1]
                f2 = f[j:]+f[:i+1]+middle
                new = regions[:h]+[(f1,s),(f2,r-s)]+regions[h+1:]
                enumerate_disks(new,n+length-1,newE)

enumerate_disks([(rim,4)],4,{tuple(sorted(e)) for e in edges(rim)})
print(dict(counts))
print("Distinct completed maps before odd-girth filter:",len(seen))
print("Missing discrete triangle vertices, bitmask -> disk count:",sorted(outcomes.items()))
print("Missing common (3/7,3/7) discrete certificate:",
      sum(n for m,n in outcomes.items() if m & 1))
if exceptions:
    print("Exceptional records: zlib/base85; each is one miss byte then 17 little-endian")
    print("edge-bit bytes, bit v*(v-1)//2+u for u<v; boundary cyclically 0,1,2,3.")
    print(b85encode(compress(bytes(exceptions),9)).decode())
```
