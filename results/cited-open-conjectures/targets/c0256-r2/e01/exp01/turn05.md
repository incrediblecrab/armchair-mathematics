```python
from itertools import combinations_with_replacement
from math import gcd
from multiprocessing import get_context
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

def forced_faces():
    # If x,2x are selected, the indicator along step x avoids 111.
    # Density >5/8 forces some length-L window with >5L/8 ones,
    # even when the window wraps. Find faces common to every such word.
    result = set()
    for L in (8, 16, 24, 32):
        target = 5*L//8 + 1
        common = {(i,j) for i in range(1,L) for j in range(i,L-i)}
        words = 0
        def visit(n, tail, ones, mask):
            nonlocal common, words
            if ones + (2*(L-n)+2)//3 < target:
                return
            if n == L:
                words += 1
                common = {(i,j) for i,j in common
                          if mask & (mask>>i) & (mask>>j) & (mask>>(i+j))}
                return
            visit(n+1, 0, ones, mask)
            if tail < 2:
                visit(n+1, tail+1, ones+1, mask | (1<<n))
        visit(0,0,0,0)
        assert words
        result.update(common)
        print("window",L,"rich words",words,"common unsigned faces",len(common),flush=True)
    # Changing either sign translates the four-point face; its existence
    # forbids selecting the corresponding Schur triple of steps.
    return sorted({tuple(sorted({s*i,t*j,s*i+t*j}))
                   for i,j in result for s in (-1,1) for t in (-1,1)})

def branch(q,a,faces):
    h,k = q//2,5*q//8+1
    d = q//a
    lo = 5*h//8+1
    hi = min((2*h-1)//3, (h//d)*(2*d//3))
    start = monotonic()
    with Solver(name="cadical195") as solver:
        add = solver.add_clause
        top = q
        def var():
            nonlocal top
            top += 1
            return top
        def site(r):
            return 1+r%q
        def count(lits,cap):
            nonlocal top
            with ITotalizer(lits=lits,ubound=cap,top_id=top) as t:
                solver.append_formula(t.cnf.clauses)
                top = t.top_id
                return list(t.rhs)

        add([-site(0)])
        add([site(a)])
        add([site(2*a)])
        pairs = {}
        for x in range(1,q):
            p = pairs[x] = var()
            add([-site(x),-site(2*x),p])
            add([-p,site(x)])
            add([-p,site(2*x)])
            if x % (2*a) == 0:
                add([-p])
                continue
            for z in range(q):
                add([-p,-site(z),-site(z+x),-site(z+2*x)])
            cuts = {tuple(sorted({(j*x)%q for j in f}-{x,2*x%q})) for f in faces}
            for cut in cuts:
                if 0 not in cut:
                    add([-p]+[-site(r) for r in cut])

        for b in (a,2*a):
            D = [var() for _ in range(q)]
            for x,v in enumerate(D):
                add([-site(x),-site(x+b),v])
                add([-v,site(x)])
                add([-v,site(x+b)])
            for x,y in combinations_with_replacement(range(1,q),2):
                add([-D[x],-D[y],-D[(x+y)%q]])

        def deficiencies(parity):
            lits = []
            cap = 0
            for r in range(parity,a,2):
                cyc = [site(r+i*a) for i in range(d)]
                end = d-d%3
                for i in range(0,end,3):
                    x,y,z = cyc[i:i+3]
                    p,v = var(),var()
                    add([x,y,p])
                    add([x,z,p])
                    add([y,z,p])
                    add([x,y,z,v])
                    lits.extend((p,v))
                lits.extend(-v for v in cyc[end:])
                cap += 2*(end//3)+d-end
            return lits,cap
        O,oc = deficiencies(1)
        E,ec = deficiencies(0)
        ob = count(O,oc-lo)
        eb = count(E,ec-k+hi)
        lb = count([site(r) for r in range(2,q,4)],h-lo)
        opts = []
        for o in range(lo,hi+1):
            g = var()
            opts.append(g)
            add([-g,-ob[oc-o]])
            add([-g,-eb[ec-k+o]])
            add([-g,-lb[h-o]])
            for x in range(2,q,2):
                D = q//gcd(q,x)
                if (h//D)*(2*D//3)<o:
                    add([-g,-pairs[x]])
        add(opts)
        step = 2
        while step<q:
            n = q//step
            cap = 5*n//8
            rhs = count([site(r) for r in range(0,q,step)],cap)
            add([-rhs[cap]])
            step *= 2
        # The odd layer plus the layer 2 mod 4 has at most h members.
        miss = q//4-(k-h)
        rhs = count([-site(r) for r in range(0,q,4)],miss)
        add([-rhs[miss]])

        m,H = 32,q//32
        dirs = []
        for w in range(1,H//2+1,2):
            g = var()
            dirs.append(g)
            for r in range(m):
                v = [site(r+m*((i*w)%H)) for i in range(H)]
                starts = [var() for _ in v]
                for i,p in enumerate(starts):
                    add([-g,v[i-1],-v[i],p])
                rhs = count(starts,1)
                add([-g,-rhs[1]])
        family = var()
        add([-family]+dirs)
        print("ready",q,"maximal pair",a,2*a,"odd range",lo,hi,
              "setup",round(monotonic()-start,2),flush=True)

        def bits(mask):
            while mask:
                t = mask & -mask
                yield t.bit_length()-1
                mask ^= t
        full = (1<<q)-1
        def shifted(M,b):
            b %= q
            return ((M>>b)|(M<<(q-b))) & full
        for label,ass in [("mod32 intervals",[family]),
                          ("unrestricted",[-family]+[-g for g in dirs])]:
            start = monotonic()
            rounds = 0
            print("start",q,a,label,flush=True)
            while solver.solve(assumptions=ass):
                model = set(solver.get_model())
                A = {r for r in range(q) if site(r) in model}
                assert len(A)>=k
                M = sum(1<<r for r in A)
                cuts = set()
                for x in sorted(A):
                    D = M & shifted(M,x)
                    for y in bits(D & (-1<<x)):
                        for z in bits(D & shifted(D,y) & (-1<<y)):
                            e = {t%q for t in (x,y,z,x+y,x+z,y+z,x+y+z)}
                            assert e<=A
                            cuts.add(tuple(sorted(e-{a,2*a})))
                            if len(cuts)>=2000:
                                break
                        if len(cuts)>=2000:
                            break
                    if len(cuts)>=2000:
                        break
                if not cuts:
                    # Independent count: test the four conditions involving z
                    # for every selected x<=y with selected x+y.
                    shifts = [shifted(M,t) for t in range(q)]
                    hits = sum((M & shifts[x] & shifts[y] & shifts[(x+y)%q]
                                & (-1<<y)).bit_count()
                               for x,y in combinations_with_replacement(sorted(A),2)
                               if (x+y)%q in A)
                    assert hits==0
                    print("COUNTEREXAMPLE",q,len(A),sorted(A),"contained triples",hits,flush=True)
                    return
                for cut in sorted(cuts):
                    add([-site(r) for r in cut])
                rounds += 1
            print("UNSAT",q,a,label,"rounds",rounds,"cumulative conflicts",
                  solver.accum_stats()["conflicts"],"seconds",round(monotonic()-start,2),
                  flush=True)

if __name__=="__main__":
    deadline = monotonic()+279
    faces = forced_faces()
    q = 1024
    candidates = [1<<j for j in range(1,10)
                  if ((q//2)//(q>>j))*(2*(q>>j)//3)>5*q//16]
    print("q",q,"normalized maximal-pair representatives",candidates,
          "signed face cuts per pair before reduction",len(faces),flush=True)
    for i,a in enumerate(candidates):
        p = get_context("fork").Process(target=branch,args=(q,a,faces))
        p.start()
        p.join(max(0,(deadline-monotonic())/(len(candidates)-i)))
        if p.is_alive():
            p.terminate()
            p.join()
            print("time limit: unfinished searches UNKNOWN",q,a,flush=True)
        elif p.exitcode:
            print("worker error",p.exitcode,flush=True)
```
