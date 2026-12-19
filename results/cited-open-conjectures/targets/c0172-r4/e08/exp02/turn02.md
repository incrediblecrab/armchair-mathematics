```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver

F = [(0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
     (2,3,11),(2,11,10),(2,10,8),(2,8,1),(1,8,9),(1,9,7),
     (7,9,13),(9,8,13),(7,13,6),(13,8,10),(6,13,10),(6,5,12),
     (5,4,12),(4,3,11),(4,11,12),(12,11,10),(6,12,10)]
rims = [(0,1,7,2),(1,0,2,7),(0,2,1,3)]
# Global 0,1,2,3,4,5 are a,b,z1,z2,z3,z4. The tip is 36.
maps, disks, choices = [], [], []
fresh = iter(range(6,36))
for i,rim in enumerate(rims):
    g = dict(zip(rim,(0,1,i+2,i+3)))
    for v in range(14):
        if v not in g:
            g[v] = next(fresh)
    maps.append(g)
    faces = [f for f in F if not set(rim[:2]) <= set(f)]
    glob = lambda f: tuple(sorted(g[v] for v in f))
    disks += [glob(f) for f in faces]
    marks = []
    for p in range(16):
        protected = {3,5,9} | {u for j,u in enumerate(rim) if p>>j & 1}
        marks.append(frozenset(glob(f) for f in faces if protected.isdisjoint(f)))
    choices.append(list(dict.fromkeys(marks)))

patterns = list(dict.fromkeys(A|B|C for A,B,C in product(*choices)))
hi = frozenset.union(*patterns)
lo = frozenset.intersection(*patterns)
assert patterns[0] == hi and lo in patterns and len(patterns) == 567
N = [set() for _ in range(36)]
for f in disks:
    for u,v in combinations(f,2):
        N[u].add(v)
        N[v].add(u)
assert min(map(len,N)) >= 3 and 1 not in N[0]
Nt = [q.copy() for q in N] + [{0,1,2}]
for v in Nt[-1]:
    Nt[v].add(36)

def untouched(M):
    return set(range(36)).difference(v for f in M for v in f)

# Seek a single coloring that works throughout the protection sweep.
# All potentially marked faces must be rainbow. A vertex needs its bare
# neighborhood tested if it can be untouched, i.e. is untouched in lo.
def solve(M, U, tip, satisfy_untipped_too=False):
    graph = Nt if tip else N
    lit = lambda v,c: 1+4*v+c
    clauses = []
    for v in range(len(graph)):
        clauses.append([lit(v,c) for c in range(4)])
        clauses.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(range(4),2))
    E = {e for f in M for e in combinations(f,2)}
    for u,v in E:
        clauses.extend([-lit(u,c),-lit(v,c)] for c in range(4))
    if tip:
        for v,c in ((0,0),(2,1),(1,2)):
            clauses.append([lit(v,c)])
    for v in U:
        neigh = N[v] if satisfy_untipped_too else graph[v]
        for c,d in combinations(range(4),2):
            clauses.append([lit(w,h) for w in neigh for h in (c,d)])
    with Solver(name='g3', bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        pos = set(s.get_model())
        return tuple(next(c for c in range(4) if lit(v,c) in pos)
                     for v in range(len(graph)))

def direct(phi,M,tip):
    # Build the actual stellated graph; no local-profile tests here.
    g = [s.copy() for s in (Nt if tip else N)]
    col = list(phi[:len(g)])
    for f in sorted(M):
        colors = {col[u] for u in f}
        if len(colors) != 3:
            return None
        w = len(g)
        for u in f:
            g[u].add(w)
        g.append(set(f))
        col.append(6-sum(colors))
    hist = Counter()
    for q in g:
        k = len({col[u] for u in q})
        if k < min(len(q),3):
            return None
        hist[k] += 1
    return dict(sorted(hist.items()))

print("distinct local markings",list(map(len,choices)),"global",len(patterns),
      "baseline marks",len(hi),"mandatory marks",len(lo),
      "potentially untouched core vertices",len(untouched(lo)))
both = solve(hi,untouched(lo),True,True)
print("common tipped/untipped witness exists",both is not None)
for tip in (True,False):
    universal = both if both is not None else solve(hi,untouched(lo),tip)
    baseline = universal if universal is not None else solve(hi,untouched(hi),tip)
    assert baseline is not None
    print("tip",tip,"universal",universal is not None,
          "local color strings (indices 0..13)",
          [''.join(str(baseline[g[v]]) for v in range(14)) for g in maps],
          "x",baseline[36] if tip else None,"baseline seen histogram",direct(baseline,hi,tip))
    checked = 0
    witnesses = {baseline}
    for M in patterns:
        if universal is not None:
            phi = universal
        else:
            phi = next((p for p in witnesses if direct(p,M,tip) is not None),None)
            if phi is None:
                phi = solve(M,untouched(M),tip)
                assert phi is not None
                witnesses.add(phi)
        assert direct(phi,M,tip) is not None
        checked += 1
    print("tip",tip,"distinct marked graphs directly witnessed",checked,
          "core witnesses used",len(witnesses))
```
