```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Glucose3

# The log gives neither the 258 words nor the incidence/port table for the
# 1,555 sectors. Do not equate these IDs with those IDs. Test an explicit
# mixed two-ring alphabet, starting with closed length-four representatives.
#
# Sector boundary in order: h,a,b,B,A; next sector starts at h,A,B.
# ID = 4*shape + 2*cap_mark + strip_mark. Shapes 0,1 use opposite
# quadrilateral diagonals; shape 2 uses a quadrilateral wheel. Each marked
# face gets its own vertex adjacent to its three corners.
def graph(word):
    n = len(word)
    nv = 1 + 2*n
    faces = []
    def fresh():
        nonlocal nv
        v = nv
        nv += 1
        return v
    def face(t, marked):
        if not marked:
            faces.append(t)
        else:
            x = fresh()
            faces.extend((t[j], t[(j+1)%3], x) for j in range(3))
    for i, tile in enumerate(word):
        j = (i+1)%n
        a,b,A,B = 1+2*i,2+2*i,1+2*j,2+2*j
        shape, flags = divmod(tile, 4)
        face((0,a,A), flags & 2)
        if shape == 0:
            strip = [(a,b,B),(a,B,A)]
        elif shape == 1:
            strip = [(a,b,A),(b,B,A)]
        else:
            q = fresh()
            quad = (a,b,B,A)
            strip = [(quad[k],quad[(k+1)%4],q) for k in range(4)]
        for t in strip:
            face(t, flags & 1)
    adj = [set() for _ in range(nv)]
    arcs = Counter()
    for t in faces:
        assert len(set(t)) == 3
        for u,v in zip(t,t[1:]+t[:1]):
            arcs[u,v] += 1
            adj[u].add(v)
            adj[v].add(u)
    boundary = {(2+2*i,2+2*((i+1)%n)) for i in range(n)}
    assert all(k == 1 for k in arcs.values())
    assert {(u,v) for u,v in arcs if (v,u) not in arcs} == boundary
    assert nv - sum(map(len,adj))//2 + len(faces) == 1
    return adj, faces

def solve(adj):
    def x(i,c): return 4*i+c+1
    colors = range(4)
    clauses = []
    for i,nb in enumerate(adj):
        clauses.append([x(i,c) for c in colors])
        clauses.extend([-x(i,c),-x(i,d)] for c,d in combinations(colors,2))
        t = min(len(nb),3)
        if t:
            for S in combinations(colors,t-1):
                clauses.append([x(j,c) for j in sorted(nb) for c in colors if c not in S])
    with Glucose3(bootstrap_with=clauses) as s:
        if s.solve():
            m = set(s.get_model())
            phi = tuple(next(c for c in colors if x(i,c) in m) for i in range(len(adj)))
            counts = tuple(len({phi[j] for j in nb}) for nb in adj)
            assert all(k >= min(3,len(nb)) for k,nb in zip(counts,adj))
            return phi, counts
    with Glucose3(bootstrap_with=clauses, with_proof=True) as s:
        assert not s.solve()
        print("CNF",clauses,"DRUP",s.get_proof(),flush=True)
    return None

tot = labeled = 0
hub = Counter()
orders = Counter()
example = (1,6,9,11)
for w in product(range(12), repeat=4):
    orbit = {w[i:]+w[:i] for i in range(4)}
    if w != min(orbit):
        continue
    adj, faces = graph(w)
    result = solve(adj)
    if result is None:
        print("UNSAT word",w,"bounded faces",faces,"outer face",(8,6,4,2))
        break
    phi,counts = result
    if w == example:
        print("example word",w,"colors",phi,"open-neighborhood counts",counts)
    hub[counts[0]] += 1
    orders[len(adj)] += 1
    tot += 1
    labeled += len(orbit)
else:
    assert tot == 5226 and labeled == 12**4
    print("SAT rotation representatives",tot,"labeled words",labeled,
          "orders", (min(orders),max(orders)), "observed hub counts",dict(sorted(hub.items())))
```
