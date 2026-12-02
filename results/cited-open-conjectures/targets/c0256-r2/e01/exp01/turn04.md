```python
from itertools import combinations_with_replacement as cwr
from math import gcd
from multiprocessing import get_context
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

def cube(q,x,y,z):
    return {i % q for i in (x,y,z,x+y,x+z,y+z,x+y+z)}

def search(q,a):
    h,k = q//2,5*q//8+1
    d = q//a
    lo = 5*h//8+1
    hi = min((2*h-1)//3,(h//d)*(2*d//3))
    fixed = {a,2*a}
    start = monotonic()
    with Solver(name="cadical195") as s:
        add = s.add_clause
        top = q
        def var():
            nonlocal top
            top += 1
            return top
        def count(lits,cap):
            nonlocal top
            with ITotalizer(lits=lits,ubound=cap,top_id=top) as t:
                s.append_formula(t.cnf.clauses)
                top = t.top_id
                return list(t.rhs)
        def site(r):
            return 1+(r%q)
        add([-site(0)])
        for b in fixed:
            add([site(b)])

        # Select a doubling pair of maximal 2-adic valuation, then normalize
        # its first entry to a by a unit. All even pairs of higher valuation
        # are consequently absent in this branch.
        pair = {}
        for x in range(1,q):
            p = pair[x] = var()
            u,v = site(x),site(2*x)
            add([-u,-v,p])
            add([-p,u])
            add([-p,v])
            if x%(2*a)==0:
                add([-p])
                continue
            for z in range(q):
                add([-p,-site(z),-site(z+x),-site(z+2*x)])

        # b in A implies D_b={x: x,x+b in A} is sum-free, precisely the
        # constraints for all cubes with b as one of their generators.
        for b in sorted(fixed):
            D = [var() for _ in range(q)]
            for x,v in enumerate(D):
                u,w = site(x),site(x+b)
                add([-u,-w,v])
                add([-v,u])
                add([-v,w])
            for x,y in cwr(range(1,q),2):
                add([-D[x],-D[y],-D[(x+y)%q]])

        # On each step-a cycle no consecutive triple is fully selected.
        # Count deficiencies below 2 per disjoint triple and 1 per leftover
        # site instead of counting all omitted sites against a weaker bound.
        def deficiencies(parity):
            lits = []
            capacity = 0
            for r in range(parity,a,2):
                cycle = [site(r+i*a) for i in range(d)]
                end = d-d%3
                for i in range(0,end,3):
                    x,y,z = cycle[i:i+3]
                    p,v = var(),var()
                    add([x,y,p])
                    add([x,z,p])
                    add([y,z,p])
                    add([x,y,z,v])
                    lits.extend((p,v))
                    capacity += 2
                lits.extend(-v for v in cycle[end:])
                capacity += d-end
            return lits,capacity
        O,oc = deficiencies(1)
        E,ec = deficiencies(0)
        ob = count(O,oc-lo)
        eb = count(E,ec-k+hi)
        lb = count([site(r) for r in range(2,q,4)],h-lo)
        options = []
        for o in range(lo,hi+1):
            g = var()
            options.append(g)
            add([-g,-ob[oc-o]])
            add([-g,-eb[ec-k+o]])
            add([-g,-lb[h-o]])
            for x in range(2,q,2):
                D = q//gcd(q,x)
                if (h//D)*(2*D//3)<o:
                    add([-g,-pair[x]])
        add(options)
        step = 2
        while step<q:
            n = q//step
            cap = 5*n//8
            rhs = count([site(r) for r in range(0,q,step)],cap)
            add([-rhs[cap]])
            step *= 2

        # A normalized interval fiber uses a common odd step w, up to sign.
        m,H = 32,q//32
        family = var()
        directions = []
        for w in range(1,H//2+1,2):
            g = var()
            directions.append(g)
            for r in range(m):
                v = [site(r+m*((i*w)%H)) for i in range(H)]
                starts = [var() for _ in v]
                for i,p in enumerate(starts):
                    add([-g,v[i-1],-v[i],p])
                rhs = count(starts,1)
                add([-g,-rhs[1]])
        add([-family]+directions)
        print("ready",q,"maximal pair",a,2*a,"odd range",lo,hi,
              "setup seconds",round(monotonic()-start,2),flush=True)

        for label,ass in [("mod32 intervals",[family]),
                          ("unrestricted",[-family]+[-g for g in directions])]:
            start = monotonic()
            rounds = 0
            while s.solve(assumptions=ass):
                model = set(s.get_model())
                A = {r for r in range(q) if site(r) in model}
                assert len(A)>=k and fixed<=A
                # For a fixed x, a cube exists exactly when D_x contains
                # y,z,y+z. Use this same identity to separate actual edges.
                bad = set()
                for x in sorted(A):
                    face = {y for y in A if (y+x)%q in A}
                    for y,z in cwr(sorted(face),2):
                        if (y+z)%q in face:
                            e = cube(q,x,y,z)
                            assert e<=A
                            bad.add(tuple(sorted(e-fixed)))
                            if len(bad)>=4000:
                                break
                    if len(bad)>=4000:
                        break
                if not bad:
                    hits = sum(cube(q,*t)<=A for t in cwr(range(q),3))
                    assert hits==0
                    print("COUNTEREXAMPLE",q,len(A),sorted(A),
                          "contained generator triples",hits,flush=True)
                    return
                for e in sorted(bad):
                    add([-site(r) for r in e])
                rounds += 1
            print("UNSAT",q,a,label,"rounds",rounds,"cumulative conflicts",
                  s.accum_stats()["conflicts"],"seconds",round(monotonic()-start,2),
                  flush=True)

if __name__=="__main__":
    q=512
    h=q//2
    candidates = [a for a in (2,4,8,16,32,64,128,256)
                  if (h//(q//a))*(2*(q//a)//3)>5*h//8]
    print("admissible maximal-pair representatives",candidates,flush=True)
    for a in candidates:
        p=get_context("fork").Process(target=search,args=(q,a))
        p.start()
        p.join(68)
        if p.is_alive():
            p.terminate()
            p.join()
            print("unfinished branch UNKNOWN",q,a,flush=True)
        elif p.exitcode:
            print("worker error",p.exitcode,flush=True)
```
