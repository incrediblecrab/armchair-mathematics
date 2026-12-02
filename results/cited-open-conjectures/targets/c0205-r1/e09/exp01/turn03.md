```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Glucose4

V = range(7)
W = range(14)
FULL = (1 << 14) - 1
H = ((0,0),(0,1),(1,1),(1,2),(2,3),(2,4),(3,4),(4,5),(5,5),(6,6))
E = tuple((7+y,x) for y,x in H)

def mask(xs):
    return sum(1 << x for x in xs)

def vertices(a):
    return [v for v in W if (a >> v) & 1]

# Compress all possible witnesses in a strongly 3-connected realization.
# If LX and RY are both nonempty, their external out- and in-neighborhoods
# require at least (3-|SX|)+(3-|SY|)=4 distinct interface arcs.
# No LX->RY arc is allowed, so none can be counted twice. Thus L is all Y
# or R is all X. Work in reverse for the latter case.
cuts = [set() for _ in E]
for reverse in (False, True):
    edges = tuple((x,y) if reverse else (y,x) for y,x in H)
    deg = Counter(u for u,v in edges)
    compact = []
    for size in range(1,8):
        for A in combinations(V,size):
            outside = sorted(set(V)-set(A))
            for a in range(3):
                # A is the pure side; B consists of separator vertices
                # of the opposite color. Other separator vertices are C.
                if any(4-deg[u] > size-1+(2-a) for u in A):
                    continue
                for B in combinations(V,a):
                    crossed = [e for e,(u,v) in enumerate(edges) if u in A and v not in B]
                    if len(crossed) != 1 or len(outside) < 2-a:
                        continue
                    e, = crossed
                    compact.append((A,B,H[e]))
                    for C in combinations(outside,2-a):
                        if reverse:
                            R = mask(A)
                            S = (mask(B) << 7) | mask(C)
                            L = FULL ^ R ^ S
                        else:
                            L = mask(A) << 7
                            S = mask(B) | (mask(C) << 7)
                            R = FULL ^ L ^ S
                        assert [i for i,(u,v) in enumerate(E) if L>>u&1 and R>>v&1] == [e]
                        cuts[e].add((L,R))
    print("R in X" if reverse else "L in Y",
          "(pure side, opposite-color separator, sole heavy (y,x)):",compact,flush=True)

eligible = [e for e in range(10) if cuts[e]]
print("expanded cuts per heavy arc, before any flow or matching test:",list(map(len,cuts)))
print("universally unsupported heavy arcs:",[H[e] for e in range(10) if not cuts[e]],flush=True)

# Optimize actual criticality over one shared adjacency, with the three-edge
# matching free; this does not assume that any other heavy arc is critical.
var = {(u,v): i for i,(u,v) in enumerate(
    ((u,v) for u in W for v in W if u!=v and (u<7 or v>=7)),1)}
cnf = []
def exactly(xs,d):
    assert 0 <= d <= len(xs)
    cnf.extend(list(c) for c in combinations(xs,len(xs)-d+1))
    cnf.extend([-v for v in c] for c in combinations(xs,d+1))

for w in W:
    exactly([v for (u,z),v in var.items() if u==w],
            (3 if w<7 else 4)-sum(u==w for u,z in E))
    exactly([v for (u,z),v in var.items() if z==w],
            (4 if w<7 else 3)-sum(z==w for u,z in E))
for i in V:
    for xs in ([var[i,7+j] for j in V],[var[j,7+i] for j in V]):
        cnf.extend([-a,-b] for a,b in combinations(xs,2))
# Total X outdegree is 21; total internal X indegree is 28-10=18.
# Hence the interface has exactly three arcs.
def crossing(L,R):
    return tuple(v for (u,w),v in var.items() if L>>u&1 and R>>w&1)

nv = len(var)
enabled = []
for row in cuts:
    nv += 1
    enabled.append(nv)
    sels = []
    for L,R in sorted(row):
        nv += 1
        sels.append(nv)
        cnf.extend([[-nv,-v] for v in crossing(L,R)])
    cnf.append([-enabled[-1],*sels])

deletions = [mask(s) for j in range(3) for s in combinations(W,j)]
assert len(deletions)==106
def adjacency(arcs):
    rows = [0]*14
    for u,v in arcs:
        rows[u] |= 1<<v
    return rows
def reach(rows,U,start=None):
    seen = todo = (U & -U) if start is None else 1<<start
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & U & ~seen
        todo |= add
        seen |= add
    return seen

rejected = calls = 0
attainer = None
with Glucose4(bootstrap_with=cnf) as solver:
    assert not solver.solve(assumptions=enabled)
    for score in range(len(eligible),-1,-1):
        for es in combinations(eligible,score):
            while True:
                calls += 1
                if not solver.solve(assumptions=[enabled[e] for e in es]):
                    break
                pos = set(v for v in solver.get_model() if v>0)
                arcs = set(E) | {edge for edge,v in var.items() if v in pos}
                rows = adjacency(arcs)
                rev = adjacency((v,u) for u,v in arcs)
                assert len(arcs)==49 and all(
                    (rows[w].bit_count(),rev[w].bit_count())==((3,4) if w<7 else (4,3))
                    for w in W)
                blocks = set()
                for S in deletions:
                    U = FULL ^ S
                    A,B = reach(rows,U),reach(rev,U)
                    for L,R in ((A,U^A),(U^B,B)):
                        if L and R:
                            assert not any(L>>u&1 and R>>v&1 for u,v in arcs)
                            blocks.add(crossing(L,R))
                if not blocks:
                    attainer = (score,arcs,rows,rev)
                    break
                rejected += 1
                for block in blocks:
                    solver.add_clause(list(block))
            if attainer is not None:
                break
        if attainer is not None:
            break

assert attainer is not None
score,arcs,rows,rev = attainer
print("exact maximum simultaneously critical heavy arcs in a strong realization:",score)
print("SAT calls; connectivity-rejected models:",calls,rejected)
print("maximizing matching (x,y):",sorted((u,v-7) for u,v in arcs if u<7<=v))
print("adjacency rows X=0..6,Y=7..13:",[vertices(r) for r in rows])
print("original strong deletion checks by size:",[
    sum(reach(rows,FULL^S)==reach(rev,FULL^S)==FULL^S
        for S in deletions if S.bit_count()==j) for j in range(3)])

critical = set()
for u,v in sorted(arcs):
    r,t = rows[:],rev[:]
    r[u] ^= 1<<v
    t[v] ^= 1<<u
    failed = []
    for S in deletions:
        U = FULL ^ S
        if reach(r,U)!=U or reach(t,U)!=U:
            failed.append(S)
    if failed:
        critical.add((u,v))
    if (u,v) in E and failed:
        S = next(S for S in failed if S.bit_count()==2)
        L = reach(r,FULL^S,u)
        R = FULL ^ S ^ L
        assert [(a,b) for a,b in arcs if L>>a&1 and R>>b&1]==[(u,v)]
        print("actual critical heavy arc and (L,S,R):",(u,v),vertices(L),vertices(S),vertices(R))
assert len(critical.intersection(E))==score and arcs-set(E)<=critical
print("direct 49 x 106 arc-deletion audit: critical",len(critical),
      "removable",len(arcs-critical),"removable heavy (y,x):",
      [(y,x) for y,x in H if (7+y,x) not in critical])
```
