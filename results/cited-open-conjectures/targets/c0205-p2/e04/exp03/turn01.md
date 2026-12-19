```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def search(m, overlap, seconds):
    # W = 0,...,m-1. Entry heads E and exit tails F. Pairing the three
    # entries with the three exits does not affect the two fan tests.
    V = range(m)
    E = set(range(3))
    F = set(range(overlap)) | set(range(3, 6-overlap))
    U = (1 << m) - 1
    em = sum(1 << i for i in E)
    fm = sum(1 << i for i in F)
    pool = IDPool()
    var = pool.id
    clauses = []
    add = clauses.append
    def atmost(xs, k):
        return CardEnc.atmost(xs, k, vpool=pool, encoding=EncType.seqcounter).clauses
    A = {(u,v):var(('arc',u,v)) for u in V for v in V if u != v}
    H = [var(('high-out',u)) for u in V]
    K = [var(('high-in',u)) for u in V]
    for u in V:
        add([H[u], K[u]])
        for arcs, low, high in [
            ([A[u,v] for v in V if v != u], 3-int(u in F), H[u]),
            ([A[v,u] for v in V if v != u], 3-int(u in E), K[u])]:
            for c in combinations(arcs, len(arcs)-low+1):
                add(list(c))
            for c in combinations(arcs, len(arcs)-low):
                add([-high,*c])
            for c in combinations(arcs, low+1):
                add([high,*(-x for x in c)])
    # Within each port class, order the degree types (01,10,11).
    for i,j in combinations(V,2):
        if (i in E,i in F) == (j in E,j in F):
            add([-H[i],H[j]])
            add([-H[i],-K[i],K[j]])
    def cross(r,c):
        return [A[i,j] for i in members(r) for j in members(c)]
    for r in range(1,U):
        add(cross(r,U^r))  # W itself must be strong, not a criticality witness.
    # In the outgoing fan condition for X in W, the boundary has size
    # |N_W^+(X)|+|X intersect F|. Equivalently, with the diagonal included
    # in the neighborhood, |N[X]| >= 3+|X minus F|. If X minus F is
    # nonempty it suffices to test that subset; otherwise singleton degree
    # bounds suffice. The incoming condition is its transpose.
    cuts = 0
    for i,j in combinations(V,2):
        rem = U ^ (1<<i) ^ (1<<j)
        r = (rem-1)&rem
        while r:
            c = rem ^ r
            if not (r & fm) or not (c & em):
                add(cross(r,c))
                cuts += 1
            r = (r-1)&rem
    # A heavy arc needs a sole-crossing fan cut, since removing it leaves
    # every singleton degree bound intact. The preceding reduction applies
    # equally after arc deletion. R,C are the interior parts of this cut;
    # all terminals can be put on the C side (owner=tail, R avoids F) or
    # all on the R side (owner=head, C avoids E).
    out_sides = {(u,i):[] for u in V for i in range(m+1)}
    in_sides = {(v,i):[] for v in V for i in range(m+1)}
    for (u,v),arc in A.items():
        key = (u,v)
        h = var(('heavy',key))
        add([-arc,-H[u],-K[v],h])
        for x in (arc,H[u],K[v]):
            add([-h,x])
        R = [var(('R',key,i)) for i in V]
        C = [var(('C',key,i)) for i in V]
        S = [var(('S',key,i)) for i in V]
        tail,head = var(('tail',key)),var(('head',key))
        add([-h,tail,head])
        add([-tail,-head])
        for o in (tail,head):
            add([-o,h])
        add([-h,R[u]])
        add([-h,C[v]])
        for i in V:
            add([-h,R[i],C[i],S[i]])
            add([-R[i],-C[i]])
            add([-R[i],h])
            add([-C[i],h])
            if i in F:
                add([-tail,-R[i]])
            if i in E:
                add([-head,-C[i]])
            out_sides[u,i].append(C[i])
            in_sides[v,i].append(R[i])
        clauses.extend(atmost(S,2))
        for (i,j),other in A.items():
            if (i,j) != key:
                add([-R[i],-C[j],-other])
        out_sides[u,m].append(tail)
        in_sides[v,m].append(head)
    # Paper's Lemma 2.1: head sides at a common tail are disjoint, as
    # are tail sides at a common head. Coordinate m represents the clique.
    for family in (out_sides,in_sides):
        for xs in family.values():
            for x,y in combinations(xs,2):
                add([-x,-y])
    start = monotonic()
    with Glucose4(bootstrap_with=clauses) as sol:
        timer = Timer(seconds, sol.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("m,overlap",m,overlap,"fan cuts",cuts,"vars",pool.top,
              "clauses",len(clauses),"result",ans,"conflicts",
              sol.accum_stats()["conflicts"],"seconds",round(monotonic()-start,2),
              flush=True)
        if ans:
            model = set(sol.get_model())
            rows = [sum(1<<j for j in V if i!=j and A[i,j] in model) for i in V]
            print("LOCAL MODEL: E,F,internal row masks",sorted(E),sorted(F),rows,
                  flush=True)
        return ans

for m in (8,9,10):
    for overlap in (0,1,2,3):
        if search(m,overlap,16):
            raise SystemExit
```
