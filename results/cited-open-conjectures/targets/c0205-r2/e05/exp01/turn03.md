```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Glucose4

# Independent audit: all ordered nonloop arcs are SAT variables. No forest,
# heavy-edge count, degree upper bound on high vertices, or preselected cut.
def audit(x, y, p, seconds):
    start = monotonic()
    n = 1 + x + y + p
    V = tuple(range(n))
    X, Y, Z = V[1:1+x], V[1+x:1+x+y], V[1+x+y:]
    T, C = Y + Z, X + Z
    edges = [(i,j) for i in V for j in V if i != j]
    av = {e:k for k,e in enumerate(edges,1)}
    clauses = []
    top = len(edges)
    def fresh():
        nonlocal top
        top += 1
        return top

    def degree(lits, high):
        lo = 4 if high else 3
        clauses.extend(list(c) for c in combinations(lits, len(lits)-lo+1))
        if not high:
            clauses.extend([-a for a in c] for c in combinations(lits,4))
    for i in V:
        degree([av[i,j] for j in V if j!=i], i in T)
        degree([av[j,i] for j in V if j!=i], i in C)

    # Every ordered cut after two deletions has a forward arc. Two deletions
    # suffice: any failed cut after fewer deletions can retain both endpoints.
    for S in combinations(V,2):
        live = [i for i in V if i not in S]
        for k in range(1,len(live)):
            for aa in combinations(live,k):
                cols = [j for j in live if j not in aa]
                clauses.append([av[i,j] for i in aa for j in cols])

    for u in T:
        for v in C:
            if u == v:
                continue
            e = av[u,v]
            mid = [w for w in V if w not in (u,v)]
            # When e exists, its two blockers must separate u from v in D-e.
            d = {i:fresh() for i in mid}
            left = {i:fresh() for i in V}
            clauses.extend([-d[a],-d[b],-d[c]] for a,b,c in combinations(mid,3))
            clauses += [[-e,left[u]],[-left[v]]]
            for w in mid:
                clauses += [[-left[w],-d[w]],[-e,-av[u,w],-av[w,v],d[w]]]
            for (i,j),f in av.items():
                if f != e and i != v and j != u:
                    clauses.append([-left[i],-f,left[j]]+([d[j]] if j in d else []))
            # Redundant direct path constraints: even without the left labels,
            # each bypass of length three must use at least one blocker.
            for a in mid:
                for b in mid:
                    if a!=b:
                        clauses.append([-e,-av[u,a],-av[a,b],-av[b,v],d[a],d[b]])

    # Lex leaders for class-preserving transpositions, plus reversal whenever
    # X and Y have equal size. The lexicographically least orbit image survives.
    def lex(image):
        pref = []
        for e in edges:
            a,b = av[e],av[image(*e)]
            if a==b:
                continue
            clauses.append(pref+[-a,b])
            k = fresh()
            clauses.append(pref+[a,b,k])
            clauses.append(pref+[-a,-b,k])
            pref = [-k]
    for cls in (X,Y,Z):
        for a,b in combinations(cls,2):
            t = list(V)
            t[a],t[b] = b,a
            lex(lambda i,j:(t[i],t[j]))
    if x==y:
        t = (0,)+Y+X+Z
        lex(lambda i,j:(t[j],t[i]))

    with Glucose4(bootstrap_with=clauses) as sat:
        status = None
        while status is None and monotonic()-start < seconds:
            sat.conf_budget(2000)
            status = sat.solve_limited()
        print("DIRECT_AUDIT", (n,x,y,p), {None:"TIME_LIMIT",False:"UNSAT",True:"SAT"}[status],
              "variables",top,"clauses",len(clauses),
              "conflicts",sat.accum_stats()["conflicts"],
              "seconds",round(monotonic()-start,2),flush=True)
        if status:
            pos = {k for k in sat.get_model() if k>0}
            print("ROOT_ZERO_ROW_MASKS",tuple(sum(1<<j for j in V if j!=i and av[i,j] in pos)
                                             for i in V),flush=True)

for profile in [(3,3,0),(3,5,0),(4,4,0),(3,4,1),(3,3,2)]:
    audit(*profile,54)
```
