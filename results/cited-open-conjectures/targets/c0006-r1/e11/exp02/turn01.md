```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="mc3ap12_"))
module = work / "rooted.py"
module.write_text(r'''
from itertools import combinations
from functools import lru_cache
from threading import Timer
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

N = 27
V = range(N)
pairs = list(combinations(V, 2))
walk = [v for i in range(6) for v in (i, 11-i)]

def build(root):
    pool = IDPool()
    fresh = pool.id
    C = []
    E = {(i,j): fresh() for i,j in pairs}
    def edge(i,j):
        return E[min(i,j), max(i,j)]

    for i,j,k in combinations(V,3):
        C.append([-edge(i,j), -edge(i,k), -edge(j,k)])

    # A blue pair must have a common red neighbour in a saturated avoider.
    for i,j in pairs:
        witnesses = []
        for k in V:
            if k in (i,j):
                continue
            w = fresh()
            witnesses.append(w)
            C.extend(([-w,edge(i,k)], [-w,edge(j,k)]))
        C.append([edge(i,j)] + witnesses)

    # In [i,j], an odd-length suffix starts at i going up; an
    # even-length suffix starts at j going down. Length is in edges.
    prev = {}
    for t in range(1,12):
        cur = {}
        for gap in range(t,N):
            for i in range(N-gap):
                j = i+gap
                sub = (i+1,j) if t % 2 else (i,j-1)
                skip = (i,j-1) if t % 2 else (i+1,j)
                take = [edge(i,j)] + ([-prev[sub]] if t > 1 else [])
                if t == 11:
                    C.append(take)
                else:
                    z = cur[i,j] = fresh()
                    C.append(take + [z])
                    if skip in cur:
                        C.append([-cur[skip],z])
        prev = cur

    other = [v for v in V if v != root]
    # G[s][q]: at least q of the first s nonroot vertices are red neighbours.
    G = [[fresh() for q in range(13)] for s in range(27)]
    C.extend([[row[0]] for row in G])
    C.extend([[-z] for z in G[0][1:]])
    member = {}
    for s,y in enumerate(other):
        e = edge(root,y)
        for q in range(1,13):
            a,b,z = G[s][q], G[s][q-1], G[s+1][q]
            C.extend(([-a,z], [-e,-b,z], [-z,a,e], [-z,a,b]))
        for q in range(1,12):
            if q-1 <= s <= 15+q:
                m = member[y,q] = fresh()
                C.append([-e,-G[s][q-1],G[s][q],m])
    C.extend(([G[26][11]], [-G[26][12]]))

    # When x is inserted at rank g, the only possible obstruction
    # on the clique plus x is one of its incident traversal edges.
    for s,x in enumerate(other):
        hits = [None] + [fresh() for _ in range(11)]
        for (y,q),m in member.items():
            if y != x:
                C.append([-hits[q],-m,edge(x,y)])
        for g in range(12):
            p = walk.index(g)
            adj = [walk[u] for u in (p-1,p+1) if 0 <= u < 12]
            ranks = [j+1 if j < g else j for j in adj]
            C.append([edge(root,x),-G[s][g],G[s][g+1]] + [hits[q] for q in ranks])

    for v in other:
        C.extend(CardEnc.atmost([edge(v,y) for y in V if y != v],
                                11,vpool=pool,encoding=EncType.seqcounter).clauses)
    return C,E,pool.top

def check(E,model,root):
    pos = set(v for v in model if v > 0)
    red = {ij for ij,e in E.items() if e in pos}
    def R(i,j):
        return (min(i,j),max(i,j)) in red
    tr = sum(R(i,j) and R(i,k) and R(j,k) for i,j,k in combinations(V,3))
    @lru_cache(None)
    def extend(i,j,at_high,left):
        if not left:
            return 1
        if j-i-1 < left:
            return 0
        if at_high:
            return sum(extend(k,j,False,left-1) for k in range(i+1,j) if not R(k,j))
        return sum(extend(i,k,True,left-1) for k in range(i+1,j) if not R(i,k))
    ap = sum(extend(i,j,True,10) for i,j in pairs if not R(i,j))
    badsat = sum(not any(R(i,k) and R(j,k) for k in V if k not in (i,j))
                 for i,j in pairs if not R(i,j))
    neigh = [v+1 for v in V if v != root and R(root,v)]
    print("CERTIFICATE: triangles, ordered AP12, unsaturated blue pairs:",
          tr,ap,badsat,"red edges:",len(red),"root:",root+1,"neighbours:",neigh,flush=True)
    print("LEX RED BITS:", ''.join(str(int(ij in red)) for ij in pairs),flush=True)
    assert (tr,ap,badsat,len(neigh)) == (0,0,0,11)

def limited(s,assumptions,seconds):
    timer = Timer(seconds,s.interrupt)
    timer.start()
    try:
        return s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
''')
sys.path.insert(0,str(work))
from rooted import *
from time import monotonic
from collections import Counter
import hashlib

print("MODULE",module,"SHA256",hashlib.sha256(module.read_bytes()).hexdigest(),flush=True)
start = monotonic()
stats = Counter()
found = False
# The CNF leaves the entire interleaving free. Try removable interval
# assumptions first to look for a witness, then unpin the neighbourhood.
for r in (5,20,7,24,1,11,0,26,13):
    if monotonic()-start > 247 or found:
        break
    cnf,E,nv = build(r)
    if not stats:
        print("first formula variables/clauses:",nv,len(cnf),flush=True)
    def edge(i,j):
        return E[min(i,j),max(i,j)]
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        for mode in ("three-cliques","interval","free"):
            offsets = [a for a in (6,8,5,9,7,10,4,11) if r not in range(a,a+11)]
            if mode == "free":
                offsets = [None]
            for a in offsets:
                remaining = 255 - (monotonic()-start)
                if remaining < 1:
                    break
                ass = []
                if a is not None:
                    mid = set(range(a,a+11))
                    ass = [edge(r,v) if v in mid else -edge(r,v) for v in V if v != r]
                    if mode == "three-cliques":
                        ass += [-edge(i,j) for i,j in pairs if (i<a and j<a) or i>=a+11]
                sec = {"three-cliques":1.1,"interval":2.5,"free":9}[mode]
                ans = limited(solver,ass,min(sec,remaining))
                stats[mode,str(ans)] += 1
                if ans is True:
                    print("SAT",r+1,mode,"interval start (0-based)",a,flush=True)
                    check(E,solver.get_model(),r)
                    found = True
                    break
                if ans is False:
                    print("UNSAT (solver result, not proof-checked)",r+1,mode,a,flush=True)
            if found:
                break
    print("through root",r+1,dict(stats),flush=True)
print("finished",dict(stats),"witness",found,flush=True)
```
