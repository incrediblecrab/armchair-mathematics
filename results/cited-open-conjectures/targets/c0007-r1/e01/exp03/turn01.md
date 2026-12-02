```python
from itertools import combinations as C
from math import comb
from multiprocessing import get_context
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

def clauses(n, k, ell, edges):
    v = range(n)
    for s in C(v, k):
        yield [-edges[e] for e in C(s, 2)]
    for s in C(v, ell):
        p = [s[t//2] if t % 2 == 0 else s[-1-t//2] for t in range(ell)]
        yield [edges[min(a,b), max(a,b)] for a,b in zip(p,p[1:])]

def verify(n, k, ell, red):
    def r(a,b):
        return (min(a,b),max(a,b)) in red
    rc = sum(all(r(i,j) for i,j in C(s,2)) for s in C(range(n),k))
    # Independent verifier: a,b,c,d,e[,f] are in increasing vertex order.
    if ell == 5:
        bp = sum(not (r(a,e) or r(b,e) or r(b,d) or r(c,d))
                 for a,b,c,d,e in C(range(n),5))
    else:
        bp = sum(not (r(a,f) or r(b,f) or r(b,e) or r(c,e) or r(c,d))
                 for a,b,c,d,e,f in C(range(n),6))
    mask = sum(1 << t for t,e in enumerate(C(range(n),2)) if e in red)
    print("CERT n,k,ell =", (n,k,ell), "red-mask =", hex(mask),
          "red-edges =", len(red), "red-cliques =", (rc,comb(n,k)),
          "blue-APs =", (bp,comb(n,ell)), flush=True)
    assert rc == bp == 0

def from_model(model, ids):
    pos = {x for x in model if x > 0}
    return {e for e,i in ids.items() if i in pos}

def seed(ell):
    m = {5:9, 6:12}[ell]
    if ell == 5:
        p = "ABBCCCDDE"
        blue = {"AB","AC","BD","CE","DE"}
        red = {(i,j) for i,j in C(range(m),2)
               if p[i] != p[j] and p[i]+p[j] not in blue}
    else:
        ids = {e:i for i,e in enumerate(C(range(m),2),1)}
        with Solver(name="g4", bootstrap_with=clauses(m,3,ell,ids)) as s:
            s.conf_budget(60000)
            res = s.solve_limited()
            print("12-vertex seed SAT status:", res, flush=True)
            if res is not True:
                return None
            red = from_model(s.get_model(),ids)
    verify(m,3,ell,red)
    joined = {(i,j) for i,j in C(range(2*m),2)
              if i < m <= j or (i%m,j%m) in red}
    verify(2*m,5,ell,joined)
    return red

def target(n,ell,red,solver):
    m = n//2
    ids = {e:i for i,e in enumerate(C(range(n),2),1)}
    print("Unrestricted", (n,ell), solver, "variables",len(ids),
          "clauses",comb(n,5)+comb(n,ell),flush=True)
    with Solver(name=solver, bootstrap_with=clauses(n,5,ell,ids),
                with_proof=True) as s:
        if red is not None:
            # Hints only; not a single edge is fixed.
            def prefer_red(i,j):
                if i == m or j == m:
                    return j-i > ell-2
                if i < m < j:
                    return True
                return (i,j) in red if j < m else (i-m-1,j-m-1) in red
            s.set_phases([idx if prefer_red(*e) else -idx for e,idx in ids.items()])
        t = monotonic()
        result = s.solve()
        print("solve", (n,ell), solver, result, round(monotonic()-t,2),
              s.accum_stats(),flush=True)
        if result:
            verify(n,5,ell,from_model(s.get_model(),ids))
            return
        proof = s.get_proof()
    print("proof lines",len(proof),"sha256",
          sha256("\n".join(proof).encode()).hexdigest(),flush=True)
    # Ignoring deletions is sound for RUP. Do not count a non-RUP trace as checked.
    with Solver(name="m22",bootstrap_with=clauses(n,5,ell,ids)) as checker:
        for i,line in enumerate(proof):
            if line.startswith("d"):
                continue
            xs = list(map(int,line.split()))
            assert xs and xs[-1] == 0
            c = xs[:-1]
            consistent,_ = checker.propagate(assumptions=[-x for x in c])
            if consistent:
                print("UNVERIFIED: addition not RUP at line",i+1,flush=True)
                return
            if not c:
                print("CHECKED empty clause", (n,ell), "at line",i+1,flush=True)
                return
            checker.add_clause(c)
    print("UNVERIFIED: no empty clause",flush=True)

ctx = get_context("fork")
seeds = {ell:seed(ell) for ell in (5,6)}
done = set()
for n,ell,solver,seconds in [(19,5,"g4",65),(25,6,"g4",85),
                             (19,5,"cadical195",46),(25,6,"cadical195",70)]:
    if n in done:
        continue
    job = ctx.Process(target=target,args=(n,ell,seeds[ell],solver))
    job.start()
    job.join(seconds)
    if job.is_alive():
        job.terminate()
        job.join()
        print("TIME LIMIT", (n,ell), solver, seconds,flush=True)
    elif job.exitcode == 0:
        done.add(n)
    else:
        print("worker exit", job.exitcode,flush=True)
```
