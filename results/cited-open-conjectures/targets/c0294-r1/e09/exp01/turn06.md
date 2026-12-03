```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# In a minimum-cycle factor with >=3 cycles, any two lengths sum to <=12.
# Test whether every nonmergeable pair admits a direction in which each
# backward arc can be charged to a distinct crossing nonedge (numerically).
def pair(q,p):
    pool = IDPool()
    with Glucose4() as sat:
        add = sat.add_clause
        def atmost(ls,k):
            if k < len(ls):
                for cl in CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                    add(cl)
        P,N,H = [[[pool.id() for j in range(p)] for i in range(q)] for _ in range(3)]
        for i in range(q):
            for j in range(p):
                x,y,h = P[i][j],N[i][j],H[i][j]
                for cl in ([x,y,h],[-x,-y],[-x,-h],[-y,-h]):
                    add(cl)
                add([-P[i][(j+1)%p],-N[(i+1)%q][j]])
                add([-h,H[0][0]])
        # If a crossing hole exists, rotate both cycles to put it at (0,0).
        # Any crossing-hole component is a star on at most three vertices:
        # its endpoints belong to one common part of size three.
        for M in (H,list(zip(*H))):
            for row in M:
                atmost(list(row),2)
                for j in range(len(row)):
                    add([-row[j],-row[(j+1)%len(row)]])
        for i,k in combinations(range(q),2):
            for j,l in combinations(range(p),2):
                block = (H[i][j],H[i][l],H[k][j],H[k][l])
                for triple in combinations(block,3):
                    add([-x for x in triple])
                for s,t in ((j,l),(l,j)):
                    add([-P[i][(s+1)%p],-P[k][(t+1)%p],
                         -N[(i+1)%q][t],-N[(k+1)%q][s]])
        for M in (P,N):
            # #H + #(not M) <= qp-1 iff #M >= #H+1.
            atmost(sum(H,[])+[-x for row in M for x in row],q*p-1)
        n = q+p
        def cycle(grid):
            arcs = [[] for _ in range(n)]
            for u in range(n):
                succ = (u+1)%q if u<q else q+(u-q+1)%p
                arcs[u].append((succ,0))
            for i in range(q):
                for j in range(p):
                    if grid[i][j]=='>':
                        arcs[i].append((q+j,P[i][j]))
                    elif grid[i][j]=='<':
                        arcs[q+j].append((i,N[i][j]))
            @lru_cache(None)
            def dp(mask,u):
                if mask==(1<<n)-1:
                    return next(((e,) for v,e in arcs[u] if v==0),None)
                for v,e in arcs[u]:
                    if not mask>>v&1:
                        tail=dp(mask|1<<v,v)
                        if tail is not None:
                            return (e,)+tail
                return None
            return dp(1,0)
        cuts = 0
        start = monotonic()
        timer = Timer(9,sat.interrupt)
        timer.start()
        try:
            while monotonic()-start<9:
                ans = sat.solve_limited(expect_interrupt=True)
                if ans is not True:
                    print((q,p),"pair obstruction",ans,"extra cycle cuts",cuts,
                          "conflicts",sat.accum_stats()["conflicts"],flush=True)
                    return
                model = set(sat.get_model())
                grid = [''.join('>' if x in model else '<' if y in model else '.'
                                for x,y in zip(pr,nr)) for pr,nr in zip(P,N)]
                cyc = cycle(grid)
                if cyc is None:
                    print((q,p),"nonmergeable using retained arcs only:",grid,
                          "counts",tuple(''.join(grid).count(c) for c in '><.'),
                          "extra cycle cuts",cuts,flush=True)
                    return
                add([-e for e in cyc if e])
                cuts += 1
            print((q,p),"timeout; extra cycle cuts",cuts,flush=True)
        finally:
            timer.cancel()
for q in range(3,7):
    for p in range(q,13-q):
        pair(q,p)
```
