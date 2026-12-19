```python
from itertools import combinations, permutations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Strengthen the path search: if P contains the root, H=G-P is
# max-part-size(H)-strong, and d^-(first,H)+d^+(last,H)>|H|,
# a Hamilton cycle of H has an edge into which all of P can be inserted.
# Encode the contrapositive for every two- and three-vertex P through 0.
def run(b):
    start = monotonic()
    V = tuple(range(15))
    I = {3,b}
    O = set(range(3,15))-I
    pool = IDPool()
    with Glucose4() as sat:
        def add(*cl):
            if any(x is True for x in cl):
                return
            sat.add_clause([x for x in cl if x is not False])
        def neg(x):
            return not x if type(x) is bool else -x
        arcs = {}
        for u,v in combinations(V,2):
            if u//3 == v//3:
                f = g = False
            elif u == 0:
                f,g = v in O,v in I
            else:
                f = pool.id()
                g = -f
            arcs[u,v],arcs[v,u] = f,g
        def thresholds(lits):
            prev = []
            for t in lits:
                curr = [pool.id() for _ in range(len(prev)+1)]
                add(neg(t),curr[0])
                for i,p in enumerate(prev):
                    add(-p,curr[i])
                    add(-p,neg(t),curr[i+1])
                prev = curr
            return prev
        paid = []
        for u in V[1:]:
            row = [arcs[u,v] for v in V if u!=v and u//3!=v//3]
            for r,limit in ((row,8),([neg(x) for x in row],9)):
                th = thresholds(r)
                for j,inc in enumerate((1,3,7),1):
                    paid.extend([th[6+j-1]]*inc)
                add(-th[limit])
        for c in CardEnc.atmost(paid,14,vpool=pool,encoding=EncType.seqcounter).clauses:
            add(*c)

        def cut(H):
            # fail => a nonempty L->R separation after at most k-1 deletions
            k = max(sum(u//3==c for u in H) for c in range(5))
            fail = pool.id()
            L = {u:pool.id() for u in H}
            R = {u:pool.id() for u in H}
            Z = {u:pool.id() for u in H}
            add(-fail,*L.values())
            add(-fail,*R.values())
            for u in H:
                add(-fail,L[u],R[u],Z[u])
                add(-L[u],-R[u])
            for c in CardEnc.atmost(list(Z.values()),k-1,vpool=pool,
                                    encoding=EncType.seqcounter).clauses:
                add(*c)
            for u in H:
                for v in H:
                    if u!=v:
                        add(-L[u],-R[v],neg(arcs[v,u]))
            return fail
        nc = np = 0
        for size in (2,3):
            for rest in combinations(V[1:],size-1):
                Q = (0,)+rest
                H = tuple(u for u in V if u not in Q)
                fail = None
                for P in permutations(Q):
                    path = [arcs[u,v] for u,v in zip(P,P[1:])]
                    if any(x is False for x in path):
                        continue
                    a,z = P[0],P[-1]
                    ls = [arcs[u,a] for u in H]+[arcs[z,u] for u in H]
                    fixed = sum(x is True for x in ls)
                    free = [x for x in ls if type(x) is int]
                    t = len(H)+1-fixed
                    if t>len(free):
                        continue
                    if fail is None:
                        fail = cut(H)
                        nc += 1
                    premise = [] if t<=0 else [-thresholds(free)[t-1]]
                    add(*(neg(x) for x in path),*premise,fail)
                    np += 1
        print("root",sorted(I),"complements",nc,"insertion implications",np,
              "vars",pool.top,"clauses",sat.nof_clauses(),flush=True)
        timer = Timer(65,sat.interrupt)
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print("result",ans,"conflicts",sat.accum_stats()['conflicts'],
              "seconds",round(monotonic()-start,2),flush=True)
        if ans is not True:
            return
        model = set(sat.get_model())
        adj = [sum(1<<v for v in V if v!=u and
                   (arcs[u,v] is True or (type(arcs[u,v]) is int and arcs[u,v] in model)))
               for u in V]
        W = (0,1,4,11,25,35,34)
        xs = [m.bit_count()-6 for m in adj]
        print("residual obstruction model, outmasks",adj,"scores",xs,
              "cost",sum(W[abs(x)] for x in xs),flush=True)
        # Exact root-started subset DP; count spanning paths closing at 0.
        dp = {(1,0):1}
        for _ in range(14):
            nxt = {}
            for (s,u),n in dp.items():
                m = adj[u]&~s
                while m:
                    w = m&-m
                    m -= w
                    key = (s|w,w.bit_length()-1)
                    nxt[key] = nxt.get(key,0)+n
            dp = nxt
        print("Hamilton cycles through 0:",sum(n for (_,u),n in dp.items() if adj[u]&1),
              flush=True)
for b in (4,6):
    run(b)
```
