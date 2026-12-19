```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def close_shape(mask):
    n = 9
    V = range(n)
    A, B = range(1,5), range(5,9)
    H = {(u,v) for u in B for v in A if mask >> (4*(u-5)+v-1) & 1}
    L = {(u,v): 1+n*u+v for u in V for v in V if u != v and not (u in B and v in A)}
    od = [3+(u in B)-sum(a==u for a,b in H) for u in V]
    ind = [3+(v in A)-sum(b==v for a,b in H) for v in V]
    cnf = []
    def degree(xs,d):
        assert 0 <= d <= len(xs)
        cnf.extend(list(c) for c in combinations(xs,len(xs)-d+1))
        cnf.extend([-x for x in c] for c in combinations(xs,d+1))
    for u in V:
        degree([x for (a,b),x in L.items() if a==u],od[u])
        degree([x for (a,b),x in L.items() if b==u],ind[u])
    heavy_w = {e:set() for e in H}
    for S in combinations(V,2):
        rem = tuple(v for v in V if v not in S)
        for k in range(1,len(rem)):
            for P in combinations(rem,k):
                Q = tuple(v for v in rem if v not in P)
                hx = [(u,v) for u in P for v in Q if (u,v) in H]
                if len(hx)>1:
                    continue
                if any(sum((u,v) in L for v in V if v not in Q)<od[u] for u in P):
                    continue
                if any(sum((u,v) in L for u in V if u not in P)<ind[v] for v in Q):
                    continue
                lx = tuple(L[u,v] for u in P for v in Q if (u,v) in L)
                if hx:
                    heavy_w[hx[0]].add(frozenset(lx))
                else:
                    cnf.append(lx)
    top = n*n
    bad = []
    for e,ws in sorted(heavy_w.items()):
        top += 1
        bad.append(top)
        opts = [top]
        minimal = []
        for xs in sorted(ws,key=len):
            if any(ys <= xs for ys in minimal):
                continue
            minimal.append(xs)
            top += 1
            opts.append(top)
            cnf.extend([-top,-x] for x in xs)
        cnf.append(opts)
    cnf.extend([-x for x in c] for c in combinations(bad,3))
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        sol.conf_budget(300000)
        sat = sol.solve_limited()
        print("order 9 mask",mask,"at most two dispensable:",sat,
              "conflicts",sol.accum_stats()["conflicts"],flush=True)
        if sat:
            pos = set(sol.get_model())
            print("SAT rows",[[v for v in V if (u,v) in H or L.get((u,v)) in pos] for u in V],flush=True)

for mask in [13278,13806,14285,14302,15838,31710]:
    close_shape(mask)

def check_join(rows):
    # Local labels in both copies are 1,...,m. The printed arc labels for
    # the reverse copy are shifted by m, giving global labels 1,...,2m.
    m = len(rows)-1
    n = 2*m
    pred = [u for u in range(1,m+1) if 0 in rows[u]]
    succ = list(rows[0])
    inside = {(u,v) for u in range(1,m+1) for v in rows[u] if v}
    base = inside | {(v+m,u+m) for u,v in inside}
    sig = Counter()
    for f in permutations(pred):
        for g in permutations(succ):
            arcs = base | set(zip(pred,[u+m for u in f])) | set(zip([u+m for u in succ],g))
            out = [0]*(n+1)
            for u,v in arcs:
                out[u] |= 1<<v
            full = (1<<(n+1))-2
            def reach(u,alive,omit=None):
                seen = todo = 1<<u
                while todo:
                    b = todo & -todo
                    todo ^= b
                    a = b.bit_length()-1
                    nbr = out[a]
                    if omit and a==omit[0]:
                        nbr &= ~(1<<omit[1])
                    new = nbr & alive & ~seen
                    seen |= new
                    todo |= new
                return seen
            without_witness = set(arcs)
            checks = 0
            for d in range(3):
                for S in combinations(range(1,n+1),d):
                    alive = full ^ sum(1<<v for v in S)
                    checks += 1
                    assert all(reach(u,alive)==alive for u in range(1,n+1) if alive>>u&1)
                    for e in tuple(without_witness):
                        u,v = e
                        if u in S or v in S:
                            continue
                        P = reach(u,alive,e)
                        if not P>>v&1:
                            Q = alive ^ P
                            assert [(a,b) for a,b in arcs if P>>a&1 and Q>>b&1]==[e]
                            without_witness.remove(e)
            assert all((out[u].bit_count(),sum(out[v]>>u&1 for v in range(1,n+1)))
                       in {(3,4),(4,3)} for u in range(1,n+1))
            sig[tuple(sorted(without_witness))] += 1
    print("near-miss joins order",n,"arcs per join",len(arcs),
          "deletion sets per join",checks,"dispensable arc tuples: multiplicities",dict(sig),flush=True)

check_join([(1,2,3),(2,3,6),(1,3,5),(1,2,4),(0,3,5,6),(0,2,4,6),(0,1,4,5)])
check_join([(2,3,4),(2,3,4),(1,4,7),(1,4,6),(2,3,5),(1,2,3,8),
            (0,1,7,8),(0,5,6,8),(0,5,6,7)])
```
