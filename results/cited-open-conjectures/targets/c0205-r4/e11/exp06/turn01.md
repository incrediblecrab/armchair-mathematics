```python
from itertools import combinations
from threading import Timer
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

def replay(n, perm, matching):
    V = range(n)
    cyc = {(u, (u+d) % n) for u in V for d in (-1, 1)}
    P, M = set(enumerate(perm)), set(matching)
    A = cyc | P | M
    assert len(A) == 3*n+n//2
    adj, rev = [0]*n, [0]*n
    for u,v in A:
        adj[u] |= 1 << v
        rev[v] |= 1 << u
    full = (1 << n)-1
    deletions = [(s, full ^ sum(1 << v for v in s))
                 for k in range(3) for s in combinations(V,k)]
    def reach(u, alive, G):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            z = G[b.bit_length()-1] & alive & ~seen
            todo |= z
            seen |= z
        return seen
    for s,alive in deletions:
        r = (alive & -alive).bit_length()-1
        assert reach(r,alive,adj) == reach(r,alive,rev) == alive
    cert = {}
    for u,v in sorted(A):
        adj[u] ^= 1 << v
        for s,alive in deletions:
            if u not in s and v not in s and not (reach(u,alive,adj) >> v & 1):
                cert[u,v] = s
                break
        adj[u] ^= 1 << v
    deg = [(rev[u].bit_count(),adj[u].bit_count()) for u in V]
    heavy = {(u,v) for u,v in A if deg[u][1]>3 and deg[v][0]>3}
    print("BFS replay:", len(deletions), "connected deletions; degrees (in,out)",
          dict(Counter(deg)), "critical/total (matching, permutation, cycle)",
          [(len(B & cert.keys()),len(B)) for B in (M,P,cyc)],
          "dispensable heavy", sorted(heavy-cert.keys()), flush=True)
    if len(cert)==len(A):
        print("CANDIDATE", perm, matching, deg, sorted(cert.items()), flush=True)
    return len(M & cert.keys())

def test18(signs):
    n = 18
    V = range(n)
    perm = [6*(u//6)+(u%6+2*signs[u//6])%6 for u in V]
    pool = IDPool()
    m = {(u,v):pool.id(('m',u,v)) for u in V for v in V
         if u//6 != v//6 and (u-v)%n not in (1,n-1)}
    C = []
    def amo(xs):
        return CardEnc.atmost(xs,1,vpool=pool,encoding=EncType.seqcounter).clauses
    for u in V:
        xs = [i for e,i in m.items() if u in e]
        C.append(xs)
        C.extend(amo(xs))
    possible = {e:[] for e in m}
    empty = 0
    sizes = Counter()
    unique = {}
    total = 0
    for a,b in combinations(V,2):
        X = set(range(a+1,b))
        Y = set(V)-X-{a,b}
        if not X or not Y:
            continue
        for L,R in ((X,Y),(Y,X)):
            total += 1
            if any(perm[u] in R for u in L):
                continue
            empty += 1
            edges = tuple(e for e in m if e[0] in L and e[1] in R)
            sizes[len(edges)] += 1
            if edges in unique:
                continue
            w = unique[edges] = pool.id(('cut',a,b,min(L)))
            xs = [m[e] for e in edges]
            C.append(xs)                         # connectivity
            if len(xs)>1:
                C.extend(cl+[-w] for cl in amo(xs))
            for e in edges:
                possible[e].append(w)
    bad = [pool.id(('exempt',u)) for u in V]
    for e,i in m.items():
        C.append([-i,bad[e[0]],*possible[e]])
    print("signs",signs,"oriented cuts",total,"permutation-empty",empty,
          "distinct matching constraints",len(unique),"crossing-domain sizes",
          sorted(sizes.items()), flush=True)
    assert total == 270
    with ITotalizer(lits=bad,ubound=9,top_id=pool.top) as t:
        with Solver(name='g4',bootstrap_with=C+t.cnf.clauses) as sol:
            def at(d,seconds):
                timer = Timer(seconds, sol.interrupt)
                timer.start()
                try:
                    res = sol.solve_limited(assumptions=[-t.rhs[d]],expect_interrupt=True)
                    chosen = None
                    if res:
                        model = set(sol.get_model())
                        chosen = sorted(e for e,i in m.items() if i in model)
                    print("at most",d,"unwitnessed matching tails:",res,flush=True)
                    return res,chosen
                finally:
                    timer.cancel()
                    timer.join()
                    sol.clear_interrupt()
            res,chosen = at(9,5)
            if res is not True:
                return
            hi = 9-replay(n,perm,chosen)
            lo = -1
            best = chosen
            tried = set()
            while hi > lo+1:
                opts = [d for d in range(lo+1,hi) if d not in tried]
                if not opts:
                    break
                d = 0 if 0 in opts else min(opts,key=lambda x: abs(2*x-lo-hi))
                tried.add(d)
                res,chosen = at(d, 18 if d==0 else 8)
                if res is False:
                    lo = d
                if res is True:
                    miss = 9-replay(n,perm,chosen)
                    assert miss<=d
                    hi,best = miss,chosen
            print("minimum missing matching witnesses IN", (lo+1,hi),
                  "permutation",perm,"attaining upper-bound matching",best,flush=True)

# Block rotations and simultaneous reversal of all arcs give sign orbits of sizes 2 and 6.
for signs in [(1,1,1),(1,1,-1)]:
    test18(signs)
```
