```python
from itertools import combinations, combinations_with_replacement as cwr
from math import gcd
from multiprocessing import get_context
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

def cube(q,x,y,z):
    return {i % q for i in (x,y,z,x+y,x+z,y+z,x+y+z)}

def branch(q,a):
    h = q//2
    k = 5*q//8+1
    omin,omax = 5*h//8+1, (2*h-1)//3
    d = q//gcd(q,a)
    omax = min(omax, (h//d)*(2*d//3))
    c = [[-1],[a+1],[2*a+1]]
    top = q
    def var():
        nonlocal top
        top += 1
        return top
    def counter(lits,ub):
        nonlocal top
        with ITotalizer(lits=lits,ubound=ub,top_id=top) as t:
            c.extend(t.cnf.clauses)
            top = t.top_id
            return list(t.rhs)

    # Count omissions along step-a cycles, keeping consecutive entries together.
    def ordered(parity):
        return [r+a*j for r in range(parity,a,2) for j in range(q//a)]
    oc = counter([-(r+1) for r in ordered(1)],h-omin)
    ec = counter([-(r+1) for r in ordered(0)],h-k+omax)
    l1 = counter([r+1 for r in range(2,q,4)],h-omin)
    opts = []
    for o in range(omin,omax+1):
        g = var()
        opts.append(g)
        # Lower bounds alone suffice: every model then has >=k elements.
        c.extend([[-g,-oc[h-o]],[-g,-ec[h-k+o]],[-g,-l1[h-o]]])
        for b in range(2,q,2):
            D = q//gcd(q,b)
            if (h//D)*(2*D//3) < o:
                c.append([-g,-(b+1),-(2*b%q+1)])
    c.append(opts)
    s = 2
    while s<q:
        size = q//s
        bnd = 5*size//8
        rhs = counter([r+1 for r in range(0,q,s)],bnd)
        c.append([-rhs[bnd]])
        s *= 2

    # Start with exactly valid cuts; separate arbitrary remaining cubes on demand.
    fixed = {a,2*a}
    edges = set()
    for x in range(1,q):
        for z in range(1,q):
            e = cube(q,x,x,z)
            if 0 not in e:
                edges.add(tuple(sorted(e-fixed)))
    for b in fixed:
        for x,y in cwr(range(1,q),2):
            e = cube(q,b,x,y)
            if 0 not in e:
                edges.add(tuple(sorted(e-fixed)))
    for e in sorted(edges,key=lambda e:(len(e),e)):
        c.append([-(r+1) for r in e])
    del edges

    # Normalizing an even doubling pair by an odd unit can rotate a fiber and
    # change its interval step to any odd unit modulo H, globally up to sign.
    # Forbid two 0->1 starts in each fiber. This also allows empty/full fibers.
    m,H = 32,q//32
    family = var()
    dirs = []
    for w in range(1,H//2+1,2):
        g = var()
        dirs.append(g)
        for r in range(m):
            v = [1+r+m*((i*w)%H) for i in range(H)]
            for i,j in combinations(range(H),2):
                c.append([-g,-v[i],v[i-1],-v[j],v[j-1]])
    c.append([-family]+dirs)
    print("q",q,"normalized pair",fixed,"odd branches",list(range(omin,omax+1)),
          "seed clauses",len(c),flush=True)
    with Solver(name="cadical195",bootstrap_with=c) as solver:
        del c
        for label,ass in [("mod32 intervals",[family]),
                          ("unrestricted",[-family]+[-g for g in dirs])]:
            start = monotonic()
            rounds = 0
            while solver.solve(assumptions=ass):
                model = set(solver.get_model())
                A = {r for r in range(q) if r+1 in model}
                assert len(A)>=k
                bad = {tuple(sorted(e-fixed)) for t in cwr(sorted(A),3)
                       if (e:=cube(q,*t)) <= A}
                if not bad:
                    # Independent exhaustive test including unselected generators.
                    hits = sum(cube(q,*t)<=A for t in cwr(range(q),3))
                    assert hits == 0
                    print("COUNTEREXAMPLE",q,len(A),sorted(A),"hits",hits,flush=True)
                    return
                for e in sorted(bad):
                    solver.add_clause([-(r+1) for r in e])
                rounds += 1
            print("UNSAT",q,a,label,"rounds",rounds,"cumulative conflicts",
                  solver.accum_stats()["conflicts"],"seconds",round(monotonic()-start,2),
                  flush=True)

if __name__=="__main__":
    q=256
    for a in (2,4,8):
        p=get_context("fork").Process(target=branch,args=(q,a))
        p.start()
        p.join(92)
        if p.is_alive():
            p.terminate()
            p.join()
            print("unfinished branch UNKNOWN",q,a,flush=True)
        elif p.exitcode:
            print("worker error",p.exitcode,flush=True)
```
