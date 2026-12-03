```python
from itertools import combinations
from functools import cache
from multiprocessing import get_context
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Quantify over all seeds satisfying the relevant Table 27 entry. This includes
# the unavailable published seed without assuming either regenerated seed is it.
def search(n, h, ell, allow_swap, pipe):
    pool = IDPool()
    var = pool.id
    V = range(n)
    pairs = list(combinations(V, 2))
    identity = tuple(V)
    with Cadical195() as solver:
        add = solver.add_clause

        def atmost(xs, k):
            for c in CardEnc.atmost(xs, k, vpool=pool,
                                    encoding=EncType.seqcounter).clauses:
                add(c)

        def onehot(xs):
            add(xs)
            atmost(xs, 1)

        F = {ij: var() for ij in pairs}  # red in the original seed order
        for i,j,k in combinations(V,3):
            add([-F[i,j], -F[i,k], -F[j,k]])

        # Inside [i,j], t strictly nested blue edges force q[t,i,j].
        # The unit clauses use the exact smaller entries of Table 27.
        q = {}
        threshold = {1:3, 2:7, 3:11, 4:16, 5:20}
        for t in range(1,h+1):
            for w in range(2*t,n+1):
                for i in range(n-w+1):
                    j = i+w-1
                    c = [F[i,j]]
                    if t > 1:
                        c.append(-q[t-1,i+1,j-1])
                    if t < h:
                        a = q[t,i,j] = var()
                        c.append(a)
                        if w > 2*t:
                            add([-q[t,i+1,j],a])
                            add([-q[t,i,j-1],a])
                        if w >= threshold.get(t,n+1):
                            add([a])
                    add(c)

        candidates = [(None, identity)]
        if allow_swap:
            for a,b,c in combinations(range(n+1),3):
                candidates.append(((a,b,c), identity[:a]+identity[b:c]
                                   +identity[a:b]+identity[c:]))
            choose = [var() for _ in candidates]
            onehot(choose)
            z = [[var() for u in V] for i in V]
            for row in z:
                onehot(row)
            for s,(_,p) in zip(choose,candidates):
                for i,u in enumerate(p):
                    add([-s,z[i][u]])

            # T[i,v] = F[p[i],v]; E[i,j] = T[i,p[j]].
            T = [[var() for v in V] for i in V]
            for i in V:
                for u in V:
                    for v in V:
                        guard, x = -z[i][u], T[i][v]
                        if u == v:
                            add([guard,-x])
                        else:
                            y = F[min(u,v),max(u,v)]
                            add([guard,-x,y])
                            add([guard,x,-y])
            E = {ij:var() for ij in pairs}
            for (i,j),x in E.items():
                for v in V:
                    guard,y = -z[j][v],T[i][v]
                    add([guard,-x,y])
                    add([guard,x,-y])
        else:
            E = F

        D = [var() for i in V]  # delete a position in the post-swap order
        onehot(D)
        for v in V:
            adj_deleted = var()
            for d in V:
                c = [-D[d],-adj_deleted]
                if v != d:
                    c.append(E[min(v,d),max(v,d)])
                add(c)
            # Every surviving red neighbourhood is a blue clique.
            atmost([E[min(v,w),max(v,w)] for w in V if w != v]
                   + [-adj_deleted], ell)

        m = {}
        for t in range(2,ell+1):
            left_next = (ell-t)%2 == 0
            for w in range(t,n+1):
                for i in range(n-w+1):
                    j = i+w-1
                    c = [E[i,j], D[i], D[j]]
                    if t > 2:
                        c.append(-(m[t-1,i+1,j] if left_next else m[t-1,i,j-1]))
                    if t < ell:
                        a = m[t,i,j] = var()
                        c.append(a)
                        if w > t:
                            # Accumulate over the endpoint free to move when
                            # this path is used to extend a larger outer edge.
                            prev = m[t,i,j-1] if left_next else m[t,i+1,j]
                            add([-prev,a])
                    add(c)

            # A long enough surviving interval contains the corresponding
            # shorter AP (or its reflection), by the exact row of Table 9.
            r = {2:3,3:5,4:8,5:10,6:13,7:15,8:18}.get(t)
            if r is not None and t < ell:
                for w in (r,r+1):
                    for i in range(n-w+1):
                        j = i+w-1
                        c = ([m[t,k,j] for k in range(i,j-t+2)] if left_next
                             else [m[t,i,k] for k in range(i+t-1,j+1)])
                        add(c + (D[i:j+1] if w == r else []))

        if not solver.solve():
            pipe.send(("UNSAT",))
        else:
            model = set(solver.get_model())
            idx = next(i for i,s in enumerate(choose) if s in model) if allow_swap else 0
            cuts,p = candidates[idx]
            d, = (i for i in V if D[i] in model)
            rows = [0]*n
            for (i,j),s in F.items():
                if s in model:
                    rows[i] |= 1<<j
                    rows[j] |= 1<<i
            pipe.send(("SAT",cuts,p,d,rows))
    pipe.close()

def verify(n,h,ell,result):
    _,cuts,p,d,rows = result
    red = lambda i,j: (rows[i] >> j) & 1
    @cache
    def nest(i,j):
        if i >= j:
            return 0
        return max(nest(i+1,j),nest(i,j-1),(1-red(i,j))+nest(i+1,j-1))
    assert nest(0,n-1) < h
    assert not any(red(i,j) and red(i,k) and red(j,k)
                   for i,j,k in combinations(range(n),3))
    order = p[:d]+p[d+1:]
    A = [[red(i,j) for j in order] for i in order]
    walk = [i//2 if i%2==0 else ell-1-i//2 for i in range(ell)]
    edges = list(zip(walk,walk[1:]))
    tr = sum(A[i][j]*A[i][k]*A[j][k] for i,j,k in combinations(range(n-1),3))
    ap = sum(all(not A[t[i]][t[j]] for i,j in edges)
             for t in combinations(range(n-1),ell))
    assert (tr,ap) == (0,0)
    print(dict(status="CERTIFIED COUNTEREXAMPLE",ell=ell,N=n-1,
               seed_row_masks=rows,max_seed_blue_nesting=nest(0,n-1),
               cuts=cuts,deleted_original_label=p[d],
               red_adjacency_matrix=["".join(map(str,row)) for row in A],
               independent_increasing_tuple_counts=(tr,ap)),flush=True)

ctx = get_context("fork")
for n,h,ell in [(24,6,10),(26,7,11)]:
    for allow_swap,limit in [(False,48),(True,82)]:
        scope = "all seeds, all single deletions, " + (
            "identity and every adjacent-interval swap" if allow_swap else "identity only")
        rx,tx = ctx.Pipe(duplex=False)
        proc = ctx.Process(target=search,args=(n,h,ell,allow_swap,tx))
        start = monotonic()
        proc.start()
        tx.close()
        proc.join(limit)
        if proc.is_alive():
            proc.terminate()
            proc.join()
            print(dict(n=n,scope=scope,status="UNKNOWN at time limit"),flush=True)
        elif proc.exitcode != 0:
            print(dict(n=n,scope=scope,status="worker error",exitcode=proc.exitcode),flush=True)
        else:
            result = rx.recv()
            print(dict(n=n,scope=scope,status=result[0],
                       seconds=round(monotonic()-start,2)),flush=True)
            if result[0] == "SAT":
                verify(n,h,ell,result)
                rx.close()
                break
        rx.close()
```
