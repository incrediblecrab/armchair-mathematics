```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# In a minimum cycle factor, orient each pair in a direction with
# at most as many reverse arcs as holes (Turn 6). Can a directed
# triangle of such pairs survive without a Hamiltonian reconnection?
def triple(sizes):
    n = sum(sizes)
    V = range(n)
    blocks = []
    pos = 0
    for s in sizes:
        blocks.append(list(range(pos,pos+s)))
        pos += s
    nxt = {u:C[(i+1)%len(C)] for C in blocks for i,u in enumerate(C)}
    pool = IDPool()
    with Glucose4() as sat:
        add = sat.add_clause
        def atmost(ls,k):
            if k < len(ls):
                for cl in CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                    add(cl)
        h = {}
        for u,v in combinations(V,2):
            h[u,v] = h[v,u] = pool.id()
        for u in V:
            add([-h[u,nxt[u]]])
            atmost([h[u,v] for v in V if u!=v],2)
        for u,v,w in combinations(V,3):
            a,b,c = h[u,v],h[v,w],h[w,u]
            for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                add([-x,-y,z])
        e = {}
        for k in range(3):
            A,B = blocks[k],blocks[(k+1)%3]
            rev,holes = [],[]
            for u in A:
                for v in B:
                    x,y,z = pool.id(),pool.id(),h[u,v]
                    e[u,v],e[v,u] = x,y
                    for cl in ([x,y,z],[-x,-y],[-x,-z],[-y,-z]):
                        add(cl)
                    rev.append(y)
                    holes.append(z)
            atmost(rev+[-x for x in holes],len(holes))
            for u in A:
                for v in B:
                    add([-e[u,nxt[v]],-e[v,nxt[u]]])
            for i,k1 in combinations(A,2):
                for j,l in combinations(B,2):
                    for s,t in ((j,l),(l,j)):
                        add([-e[i,nxt[s]],-e[k1,nxt[t]],-e[t,nxt[i]],-e[s,nxt[k1]]])
        for a in blocks[0]:
            for b in blocks[1]:
                for c in blocks[2]:
                    for i,j,k in ((a,b,c),(a,c,b)):
                        add([-e[i,nxt[j]],-e[j,nxt[k]],-e[k,nxt[i]]])
        # Rotating the first two cycles never changes majority directions.
        A,B = blocks[:2]
        for u in A:
            for v in B:
                add([-h[u,v],h[A[0],B[0]]])
        def hamilton(model):
            adj = [[(nxt[u],0)] for u in V]
            for (u,v),x in e.items():
                if x in model:
                    adj[u].append((v,x))
            @lru_cache(None)
            def dp(mask,u):
                if mask==(1<<n)-1:
                    return next(((x,) for v,x in adj[u] if v==0),None)
                for v,x in adj[u]:
                    if not mask>>v&1:
                        t = dp(mask|(1<<v),v)
                        if t is not None:
                            return (x,)+t
                return None
            return dp(1,0)
        cuts = 0
        start = monotonic()
        timer = Timer(12,sat.interrupt)
        timer.start()
        try:
            while monotonic()-start<12:
                ans = sat.solve_limited(expect_interrupt=True)
                if ans is not True:
                    print(sizes,"triangle obstruction",ans,"extra cuts",cuts,
                          "conflicts",sat.accum_stats()["conflicts"],flush=True)
                    return
                model = set(sat.get_model())
                cyc = hamilton(model)
                if cyc is None:
                    print(sizes,"nonmergeable retained graph; crossing matrices",
                          [[''.join('>' if e[u,v] in model else '<' if e[v,u] in model else '.'
                                    for v in blocks[(j+1)%3]) for u in blocks[j]]
                           for j in range(3)],"extra cuts",cuts,flush=True)
                    return
                add([-x for x in cyc if x])
                cuts += 1
            print(sizes,"timeout","extra cuts",cuts,flush=True)
        finally:
            timer.cancel()
for a in range(3,6):
    for b in range(a,7):
        for c in range(b,16-a-b):
            if a+b+c<=12 or a+b+c==15:
                triple((a,b,c))
```
