```python
from collections import defaultdict, deque
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def search(p, t, budget):
    # Contract A_i -> B_i in the heavy forest. Its periodic quotient must
    # still be a forest: a nonbacktracking cycle lifts to a closed walk
    # after at most t traversals. Include parallel-edge cycles.
    m, n = p*t, 2*p*t
    need = (3+t-1)//t
    if need > p-1:
        return "excluded by reverse-crossing count and forest bound"
    deadline = monotonic()+budget
    fixed = {(i,(i+1)%m) for i in range(m)}
    fixed |= {(m+i,m+(i-1)%m) for i in range(m)} | {(i,m+i) for i in range(m)}
    pool = IDPool()
    orbit, var, reps = defaultdict(list), {}, {}
    for u in range(n):
        for v in range(n):
            if (u,v) in fixed or u == v:
                continue
            if u<m<=v and u%p == (v-m)%p:
                continue
            key = (u//m,u%p,v//m,(v-u)%m)
            a = pool.id(key)
            var[u,v] = a
            orbit[a].append((u,v))
            if u%m < p:
                reps[a] = (u,v)
    ids = list(orbit)
    switches = [a for a,(u,v) in reps.items() if u<m<=v]
    hrep = {**{-(i+1):(i,m+i) for i in range(p)}, **{a:reps[a] for a in switches}}
    excuse = {a:pool.id() for a in hrep}
    cnf = []
    for u in list(range(p))+list(range(m,m+p)):
        for row in ([var[u,v] for v in range(n) if (u,v) in var],
                    [var[v,u] for v in range(n) if (v,u) in var]):
            if len(row)<2:
                return "no degree-feasible graph"
            assert len(row) == len(set(row))
            cnf.extend(CardEnc.equals(row,2,vpool=pool).clauses)
    cnf.extend(CardEnc.atleast(switches,need,vpool=pool).clauses)
    cnf.extend(CardEnc.atmost(switches,p-1,vpool=pool).clauses)
    with ITotalizer(list(excuse.values()),ubound=2*p-1,top_id=pool.top) as tot:
        cnf.extend(tot.cnf.clauses)
        rhs = list(tot.rhs)
        pool = IDPool(start_from=tot.top_id+1)

    def forest_cycle(active):
        adj = [[] for _ in range(p)]
        for a in switches:
            if a not in active:
                continue
            u,v = reps[a]
            i,j = u%p,(v-m)%p
            parent = {i:None}
            q = deque([i])
            while q and j not in parent:
                x = q.popleft()
                for y,e in adj[x]:
                    if y not in parent:
                        parent[y] = (x,e)
                        q.append(y)
            if j in parent:
                cycle = [a]
                while j!=i:
                    j,e = parent[j]
                    cycle.append(e)
                return cycle
            adj[i].append((j,a))
            adj[j].append((i,a))

    def obligation(g,a):
        # If required, e is the only L->R arc. Each intact rail is a
        # directed cycle. Both separators must not be on one rail:
        # otherwise the intact rail is monochromatic, and its matching
        # forces |L|<=1 or |R|<=1, impossible for a heavy critical arc.
        e = hrep[a]
        L = [pool.id() for _ in range(n)]
        R = [pool.id() for _ in range(n)]
        S = [pool.id() for _ in range(n)]
        for l,r,s in zip(L,R,S):
            for cl in ([l,r,s],[-l,-r],[-l,-s],[-r,-s]):
                g.add_clause(cl)
        for side in (S[:m],S[m:]):
            g.append_formula(CardEnc.equals(side,1,vpool=pool).clauses)
        guard = [excuse[a]] + ([-a] if a>0 else [])
        g.add_clause(guard+[L[e[0]]])
        g.add_clause(guard+[R[e[1]]])
        for u,v in fixed:
            if (u,v)!=e:
                g.add_clause([-L[u],-R[v]])
        for (u,v),b in var.items():
            if (u,v)!=e:
                g.add_clause([-b,-L[u],-R[v]])

    V = (1<<n)-1
    small = [sum(1<<v for v in S) for k in range(3) for S in combinations(range(n),k)]
    def reach(adj,seed,live):
        seen = front = seed
        while front:
            q = 0
            while front:
                bit = front & -front
                front ^= bit
                q |= adj[bit.bit_length()-1]
            front = q & live & ~seen
            seen |= front
        return seen

    def audit(active):
        E = set(fixed)
        for a in active:
            E.update(orbit[a])
        out,inc = [0]*n,[0]*n
        for u,v in E:
            out[u] |= 1<<v
            inc[v] |= 1<<u
        assert all((inc[u].bit_count(),out[u].bit_count()) ==
                   ((3,4) if u<m else (4,3)) for u in range(n))
        for S in small:
            live = V^S
            seed = live & -live
            for adj in (out,inc):
                seen = reach(adj,seed,live)
                if seen != live:
                    L,R = (seen,live^seen) if adj is out else (live^seen,seen)
                    assert not any((L>>u)&(R>>v)&1 for u,v in E)
                    return {a for (u,v),a in var.items() if (L>>u)&(R>>v)&1},None
        cuts = {}
        for a,(u,v) in hrep.items():
            if a>0 and a not in active:
                continue
            ob = 1<<v
            out[u] ^= ob
            cert = None
            for S in small:
                if S & ((1<<u)|ob):
                    continue
                L = reach(out,1<<u,V^S)
                if not L&ob:
                    R = V^(L|S)
                    assert [(x,y) for x,y in E if (L>>x)&(R>>y)&1] == [(u,v)]
                    cert = (L,S,R)
                    break
            out[u] ^= ob
            cuts[a] = cert
        return None,cuts

    with Glucose4(bootstrap_with=cnf) as g:
        encoded = set()
        for a in hrep:
            if a<0:
                obligation(g,a)
                encoded.add(a)
        for d in range(2*p):
            while True:
                left = deadline-monotonic()
                if left<=0:
                    return ("minimum redundant heavy orbits >=",d,"unfinished")
                timer = Timer(left,g.interrupt)
                timer.start()
                try:
                    sat = g.solve_limited(assumptions=[-rhs[d]],expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    g.clear_interrupt()
                if sat is None:
                    return ("minimum redundant heavy orbits >=",d,"unfinished")
                if not sat:
                    break
                model = set(g.get_model())
                active = set(ids)&model
                cyc = forest_cycle(active)
                if cyc:
                    g.add_clause([-a for a in cyc])
                    continue
                intact_bad,cuts = audit(active)
                if intact_bad is not None:
                    g.add_clause(sorted(intact_bad))
                    continue
                defective = [a for a,z in cuts.items() if z is None]
                if len(defective)<=d:
                    assert len(defective)==d
                    print("attainer p,t",p,t,"extra chord reps",sorted(reps[a] for a in active),
                          "critical (arc:L,S,R bitmasks)",
                          [(hrep[a],z) for a,z in cuts.items() if z is not None],
                          "redundant",sorted(hrep[a] for a in defective),flush=True)
                    return ("EXACT minimum redundant heavy orbits",d,"out of",len(cuts),
                            "in this attainer")
                new = [a for a in defective if a not in encoded and excuse[a] not in model]
                assert new
                for a in new:
                    obligation(g,a)
                    encoded.add(a)
        return "no strongly 3-connected forest-compatible graph"

start = monotonic()
for p,t,b in [(2,2,5),(2,3,8),(2,4,8),(3,2,12),(3,3,12),(4,1,16),
              (4,2,20),(5,1,22),(3,4,15),(4,3,20),(5,2,24),
              (6,1,20),(6,2,20),(7,1,15),(8,1,15)]:
    left = 255-(monotonic()-start)
    if left<2:
        break
    print("RESULT",p,t,search(p,t,min(b,left)),flush=True)
```
