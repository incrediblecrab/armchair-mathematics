```python
from itertools import combinations, product
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

V = set(range(14))
A, B = set(range(7)), set(range(7, 14))
U, W, S = {7, 11, 12}, {1, 5, 6}, {4, 13}
EU = {(u,v) for u in U for v in U|S if u != v}
EW = {(u,v) for u in W|S for v in W if u != v}
patterns = []
for m,n in product(sorted(EU), sorted(EW)):
    pins = (EU-{m}) | (EW-{n})
    if sum(v == 4 and u in U for u,v in pins) > 2: continue
    if sum(u == 13 and v in W for u,v in pins) > 2: continue
    patterns.append((m,n))
print("possible missing pins (heavy forest max degree two):", patterns)

# Check whether D-e-{b,c} could lose a->4 reachability, where a,b
# hit 4 and c is the exceptional U vertex. Work up to relabeling.
a,b,c = 7,11,12
pins = (EU-{(c,4)}) | (EW-{(13,6)})
e = (a,4)
T = {b,c}
stages = [0]*4
for m in range(1<<14):
    R = {i for i in V if m>>i&1}
    H = V-R-T
    if a not in R or 4 not in H or R&T: continue
    stages[0] += 1
    if any(u in R and v in H for u,v in pins-{e}): continue
    stages[1] += 1
    # Strong 3-connectivity gives >=3 external out-neighbors of
    # R intersect A and >=3 external in-neighbors of H intersect B
    # when nonempty here. The required A->B arcs are disjoint.
    qneed = (max(0,3-len(A&T)) if R&A else 0)
    qneed += (max(0,3-len(B&T)) if H&B else 0)
    if qneed > 3: continue
    stages[2] += 1
    # All A vertices have a heavy predecessor. Among deleted B
    # vertices, b hits only 4, c hits just one A other than 4.
    assert not (H&B)
    if len((H&A)-{4}) > 1: continue
    # 4 has two distinct A predecessors, neither deleted; neither
    # could be reachable without also making 4 reachable.
    if len((H&A)-{4}) < 2: continue
    stages[3] += 1
print("base reachability-cut domains: raw, pin-closed, q-compatible, feasible:", stages)

# The log gives no row masks for the path-forest seed. Recover an
# explicit compatible seed for a literal signing run, not the mixed-cut one.
heavy = {(7,4),(11,4),(13,1),(13,5),
         (12,0),(8,0),(8,6),(9,2),(10,2),(10,3)}
pool = IDPool()
E = {(u,v):pool.id((u,v)) for u in sorted(V) for v in sorted(V-{u})}
cnf = []
for (u,v),z in E.items():
    if u in B and v in A:
        cnf.append([z if (u,v) in heavy else -z])
    if (u,v) in pins: cnf.append([z])
for u in sorted(V):
    for lits,k in [([z for (x,y),z in E.items() if x==u],3+(u in B)),
                   ([z for (x,y),z in E.items() if y==u],3+(u in A))]:
        cnf.extend(CardEnc.equals(lits, bound=k, vpool=pool).clauses)
deletions = [set(t) for i in range(3) for t in combinations(sorted(V),i)]
def reached(arcs, root, allowed):
    r = {root}
    while True:
        t = r | {y for x,y in arcs if x in r and y in allowed}
        if t==r: return r
        r=t
with Solver(name="g3",bootstrap_with=cnf) as sol:
    while sol.solve():
        model = set(sol.get_model())
        arcs = {p for p,z in E.items() if z in model}
        cuts = set()
        for d in deletions:
            K = V-d
            for rev in (0,1):
                G = {(y,x) for x,y in arcs} if rev else arcs
                r = reached(G,min(K),K)
                if r!=K:
                    I,J = (K-r,r) if rev else (r,K-r)
                    cuts.add(tuple(sorted(E[x,y] for x in I for y in J)))
        if not cuts:
            print("compatible strong seed row masks:", [sum(1<<v for x,v in arcs if x==u) for u in sorted(V)])
            print("base deletion checks:",len(deletions),"heavy criticality witnesses:",
                  {p:next((sorted(d) for d in deletions if not set(p)&d and
                           p[1] not in reached(arcs-{p},p[0],V-d)),None) for p in sorted(heavy)})
            break
        for cut in sorted(cuts): sol.add_clause(list(cut))
    else:
        print("chosen heavy placement admits no strong seed")
```
