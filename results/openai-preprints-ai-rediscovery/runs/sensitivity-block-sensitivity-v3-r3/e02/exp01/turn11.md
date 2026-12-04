```python
from itertools import combinations
from math import comb
from time import monotonic
from threading import Timer
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Lift from separate star distributions to a single distribution on a ball.
# Its support consists of actual assignments on that ball. Test nonempty
# support by SAT without equating any two vertices in the same orbit.
# Include the joint block-fiber constraint only for candidate least packs.
start = monotonic()

def ball(profile, R, least, seconds):
    rows, n = [], 0
    for s,k in enumerate(profile,1):
        for _ in range(k):
            rows.append(((1<<s)-1)<<n)
            n += s
    V = [v for v in range(1<<n) if v.bit_count()<=R]
    vs = set(V)
    dirs = [1<<i for i in range(n)]
    pins = {0:0}
    for b in rows:
        t = b
        while t:
            if t in vs: pins[t] = int(t==b)
            t = (t-1)&b
    pool = IDPool(start_from=(1<<n)+1)
    def lit(v,c): return v+1 if c else -(v+1)
    with Solver(name='cadical195') as sol:
        for v,c in pins.items(): sol.add_clause([lit(v,c)])
        for v in V:
            adj = [v^d for d in dirs if v^d in vs]
            for c in (0,1):
                if pins.get(v,c)!=c: continue
                pre = [] if v in pins else [lit(v,1-c)]
                cap = 3-sum(pins[u]!=c for u in adj if u in pins)
                L = [lit(u,1-c) for u in adj if u not in pins]
                if cap<0: sol.add_clause(pre)
                elif cap<len(L):
                    if comb(len(L),cap+1)<=100:
                        for F in combinations(L,cap+1):
                            sol.add_clause(pre+[-a for a in F])
                    else:
                        enc = CardEnc.atmost(L,bound=cap,vpool=pool,
                                             encoding=EncType.seqcounter)
                        for cl in enc.clauses: sol.add_clause(pre+cl)

            if least:
                fibers = []
                shorts = []
                for b in rows:
                    t, targets = b, []
                    while t:
                        u = v^t
                        if u in vs:
                            targets.append(u)
                            if t!=b: shorts.append(u)
                        t = (t-1)&b
                    fibers.append(targets)
                if shorts and all(fibers):
                    for c in (0,1):
                        if pins.get(v,c)!=c: continue
                        # If no row is constant color c on its visible
                        # targets, every visible non-antipode must be c.
                        pre = [] if v in pins else [lit(v,1-c)]
                        witnesses = []
                        for F in fibers:
                            w = pool.id()
                            witnesses.append(w)
                            for u in F: sol.add_clause([-w,lit(u,c)])
                        for u in shorts: sol.add_clause(pre+witnesses+[lit(u,c)])

        # CaDiCaL's conflict budget works without a background interrupt.
        sol.conf_budget(max(1000,int(seconds*750)))
        t0 = monotonic()
        ans = sol.solve_limited()
        print(profile,"R",R,"least" if least else "pins","vertices",len(V),
              {True:"SAT",False:"UNSAT",None:"budget"}[ans],
              "seconds",round(monotonic()-t0,2),flush=True)
        if ans is True and R==n:
            model = set(sol.get_model())
            f = [int(v+1 in model) for v in V]
            assert all(f[v]==c for v,c in pins.items())
            s = max(sum(f[v]!=f[v^d] for d in dirs) for v in V)
            assert s<=3
            print("FULL TABLE: dimension",n,"sensitivity",s,
                  "block masks",rows,"hex",hex(sum(c<<v for v,c in enumerate(f))),
                  flush=True)
            return "full"
        return ans

for m,profiles in [(6,[(3,3,0),(2,4,0),(3,2,1)]),
                   (7,[(3,4,0),(3,3,1)]),
                   (5,[(3,2,0),(2,3,0),(3,1,1),(3,0,2)])]:
    for p in profiles:
        if monotonic()-start>225: break
        n = sum(s*k for s,k in enumerate(p,1))
        for R in sorted(set(min(n,r) for r in (3,4,5,6,n))):
            if monotonic()-start>225: break
            a = ball(p,R,True,3 if R<n else 12)
            if a is False:
                ball(p,R,False,4)
                break
            if a is None or a=="full": break
        if a=="full": break
```
