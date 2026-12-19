```python
from collections import Counter
from itertools import permutations
import hashlib
from pathlib import Path
import networkx as nx

# Close the order-23 root-triangle cases using the complete order-21 and
# order-19 strong-stub censuses. Check both lifts on every possible local
# graph and every legal boundary coloring, not just one witness per shape.
def edge(a, b):
    return (a, b) if a < b else (b, a)

def context(uv, shared):
    # Old root = 0, old leaf = 1, neighbors of root = 2,3.
    # Include every edge incident to 2 or 3. Their other neighbors may
    # coincide, and 2,3 may themselves be adjacent.
    E = {(0,1), (0,2), (0,3)}
    if uv:
        E.add((2,3))
    nxt = 4
    for _ in range(shared):
        E.update([(2,nxt), (3,nxt)])
        nxt += 1
    for v in (2,3):
        for _ in range(2-uv-shared):
            E.add((v,nxt))
            nxt += 1
    return tuple(sorted(E))

def rows(E):
    G = nx.Graph()
    G.add_edges_from(E)
    L = nx.line_graph(G)
    D = {edge(*e): {edge(*f):d for f,d in
                    nx.single_source_shortest_path_length(L,e).items()}
         for e in L}
    return [[D[e][f] for f in E] for e in E]

def words(E, D):
    assert E[0] == (0,1)
    w = [2]
    def visit(i):
        if i == len(E):
            yield tuple(w)
            return
        for c in range(6):
            if all(w[j] != c or D[i][j] >= 2 + (c >= 2) for j in range(i)):
                w.append(c)
                yield from visit(i+1)
                w.pop()
    yield from visit(1)

def verify(E, D, w, stub):
    assert w[E.index(stub)] == 2 and all(0 <= c < 6 for c in w)
    for i,c in enumerate(w):
        for j in range(i):
            assert c != w[j] or D[i][j] >= 2 + (c >= 2), (E, w, i, j)

def lifts(E):
    # Triangle: replace the old root by triangle 0,x,y, with the old
    # external arms rerouted to x and y. Stub remains (0,1).
    x,y = 10,11
    tri = tuple(sorted((set(E)-{(0,2),(0,3)}) |
                       {edge(2,x),edge(3,y),edge(0,x),edge(0,y),edge(x,y)}))
    def triangle(w):
        v = dict(zip(E,w))
        a,b = v.pop((0,2)),v.pop((0,3))
        v[edge(2,x)],v[edge(3,y)] = a,b
        p,q = next((p,q) for p,q in permutations((0,1)) if p!=a and q!=b)
        v[edge(0,x)],v[edge(0,y)] = p,q
        v[edge(x,y)] = 2
        t = next(c for c in range(3,6) if c not in (a,b))
        v[(0,1)] = t
        # Apply this permutation to the entire coloring, including the exterior.
        return tuple(2 if v[e]==t else t if v[e]==2 else v[e] for e in tri)

    # Diamond: the old leaf 1 becomes z in the diamond z-x-r-y-z.
    # The new root is r and the new stub is (r,s).
    r,s = 12,13
    extra = {edge(1,x):0, edge(x,r):1, edge(r,y):0, edge(y,1):1,
             edge(x,y):3, edge(r,s):2}
    dia = tuple(sorted(set(E) | set(extra)))
    def diamond(w):
        v = dict(zip(E,w))
        v.update(extra)
        return tuple(v[e] for e in dia)

    return ((tri,(0,1),triangle), (dia,edge(r,s),diamond))

totals = Counter()
digest = hashlib.sha256()
for uv in (0,1):
    for shared in range(3-uv):
        E = context(uv,shared)
        D = rows(E)
        targets = [(H,rows(H),s,lift) for H,s,lift in lifts(E)]
        count = 0
        for w in words(E,D):
            for name,(H,DH,s,lift) in zip(("triangle","diamond"),targets):
                out = lift(w)
                verify(H,DH,out,s)
                digest.update(bytes(out))
                totals[name] += 1
            count += 1
        print("old neighbors adjacent =",uv,"shared external neighbors =",shared,
              "legal words =",count,"failed lifts = 0")
print("verified lifts",dict(totals),"SHA256",digest.hexdigest())

# The local check extends to an arbitrary exterior: the triangle only
# lengthens old routes, and any old edge conflicting with a new triangle
# edge is incident to 2 or 3. In the diamond, all connections to the old
# graph pass through its old stub. Additional edges between local boundary
# vertices cannot introduce a new-to-old conflict without touching a new
# endpoint or one of its neighbors, all of whose old incidences are present.

# Inverting the lifts at a triangle root r with neighbors x,y:
# if x,y have distinct third neighbors, contract r,x,y to a degree-2 root;
# otherwise remove the four diamond vertices; the remaining neighbor of
# the diamond is the degree-2 root. Each inverse is unique up to rooted
# isomorphism. Outside these cases suppression gives a marked SIMPLE edge.
B = {5:1,7:4,9:19,11:114,13:839,15:7618,17:83134,19:1059165,21:15337962}
assert 91 + B[9] + B[7] == B[11]
assert (5214+1076+50+1+316+8) + B[13] + B[11] == B[15]
tait = sum((8717,2897545,42802670,181696894))
non_tait = sum((0,2138,81280,3612845))
B[23] = tait + non_tait + B[21] + B[19]
print("order 23 classes by construction:",
      {"marked Tait":tait, "marked non-Tait":non_tait,
       "distinct-neighbor triangle":B[21], "diamond":B[19]})
print("order 23 total",B[23],"all odd orders through 23",sum(B.values()))
print("three-copy hub orders at |B|=23,25:",3*23+1,3*25+1)

# Check only for an explicitly named offline copy of [10], not the
# supplied secondary quotation. No network access or system-wide search.
matches = set()
for base in (Path("."),Path("papers"),Path("references")):
    if base.is_dir():
        for pat in ("*2402.18353*","*2402_18353*","*Liu*Yu*","*liu*yu*"):
            matches.update(str(p) for p in base.glob(pat) if p.is_file())
print("named offline primary-source candidates:",sorted(matches))
```
