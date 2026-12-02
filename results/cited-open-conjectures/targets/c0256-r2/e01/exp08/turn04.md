```python
from itertools import combinations_with_replacement
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Necessary two-coset test for the same independent-unit window family.
# Write H=N/4, E=(A intersect 4Z)/4. Summing B3(x,x,x) over odd x
# gives |A outside 4Z|<=N/2, hence |E|>H/2. If the even subgroup
# meets the conjectured bound, the odds have density >5/8. One of the
# two odd cosets mod 4 then gives C in Z_H of size >5H/8.
# E is cube-free, and E cannot contain x,y,x+y when C contains a
# translate of {0,x,y,x+y}. Each of E,C has Q=q/4 independent windows.
def run(q,m,sec):
    Q = q//4
    h = Q*m
    E = [i+1 for i in range(h)]
    C = [i+1+h for i in range(h)]
    pool = IDPool(start_from=2*h+1)
    cnf = [[-E[0]]]
    def atmost(v,b):
        if b<len(v):
            cnf.extend(CardEnc.atmost(v,b,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(v,b):
        cnf.extend(CardEnc.atleast(v,b,vpool=pool,encoding=EncType.totalizer).clauses)
    atleast(E,h//2+1)
    atleast(C,5*h//8+1)
    # Only for this necessary test, C can be translated freely. Take its
    # densest fiber to residue 0, normalize that slope by a common unit
    # dilation, then translate by a multiple of Q to start its window at 0.
    prefix = 5*m//8+1
    cnf.extend([[C[Q*j]] for j in range(prefix)])
    cnf.extend([[-C[Q*j],C[Q*(j-1)]] for j in range(1,m)])
    units = list(range(1,m//2,2))
    for vs in (E,C):
        for r in range(Q):
            if vs is C and r==0:
                continue
            ds = [pool.id() for _ in units]
            cnf.append(ds)
            for u,d in zip(ds,units):
                order = [vs[r+Q*(pow(d,-1,m)*j%m)] for j in range(m)]
                starts = [pool.id() for j in order]
                for j,v in enumerate(order):
                    cnf.append([-u,order[j-1],-v,starts[j]])
                atmost(starts,1)
    def clause(lits):
        cnf.append(sorted({-v for v in lits}))
    def edge(x,y,z):
        return {E[x],E[y],E[z],E[(x+y)%h],E[(x+z)%h],E[(y+z)%h],E[(x+y+z)%h]}
    for x in range(1,h):
        xx = 2*x%h
        if not xx:
            continue
        for z in range(h):
            if z:
                clause(edge(x,x,z))
            clause([E[x],E[xx],C[z],C[(z+x)%h],C[(z+xx)%h]])
    mask = (1<<h)-1
    def shifts(A):
        b = sum(1<<i for i in A)
        return b,[((b>>j)|(b<<(h-j))) & mask for j in range(h)]
    cb,sh = shifts([Q*j for j in range(prefix)])
    for x,y in combinations_with_replacement(range(Q,h,Q),2):
        p = (x+y)%h
        if cb & sh[x] & sh[y] & sh[p]:
            clause([E[x],E[y],E[p]])
    def hits(e,c,limit):
        eb,es = shifts(e)
        cb,cs = shifts(c)
        found = set()
        for x,y in combinations_with_replacement(sorted(e),2):
            p = (x+y)%h
            if p not in e:
                continue
            for mixed,zs in [(False,eb & es[x] & es[y] & es[p] & (-1<<y)),
                             (True,cb & cs[x] & cs[y] & cs[p])]:
                while zs:
                    bit = zs & -zs
                    z = bit.bit_length()-1
                    lits = ({E[x],E[y],E[p],C[z],C[(z+x)%h],C[(z+y)%h],C[(z+p)%h]}
                            if mixed else edge(x,y,z))
                    found.add(tuple(sorted(-v for v in lits)))
                    if len(found)==limit:
                        return found
                    zs -= bit
        return found
    def pars(A):
        out = []
        for r in range(Q):
            for d in units:
                J = {d*j%m for j in range(m) if r+Q*j in A}
                a = next((j for j in J if (j-1)%m not in J),0)
                if {(a+j)%m for j in range(len(J))}==J:
                    out.append((d,a,len(J)))
                    break
            else:
                raise AssertionError("not a window")
        return out
    rounds = cuts = 0
    start = monotonic()
    with Minisat22(bootstrap_with=cnf) as s:
        timer = Timer(sec,s.interrupt)
        timer.daemon = True
        timer.start()
        status = "UNKNOWN"
        try:
            while monotonic()-start < sec:
                ans = s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    status = "UNSAT" if ans is False else "UNKNOWN"
                    break
                rounds += 1
                model = set(s.get_model())
                e = {i for i in range(h) if E[i] in model}
                c = {i for i in range(h) if C[i] in model}
                bad = hits(e,c,1600)
                if not bad:
                    assert len(e)>h//2 and len(c)>5*h//8
                    print("RELAXATION WITNESS ONLY; E,C parameters",pars(e),pars(c),
                          "sizes",len(e),len(c),flush=True)
                    status = "SAT"
                    break
                for cl in sorted(bad):
                    s.add_clause(cl)
                cuts += len(bad)
        finally:
            timer.cancel()
            timer.join()
    print("q M N Q H; two-coset result, models cuts seconds:",
          q,m,4*h,Q,h,status,rounds,cuts,round(monotonic()-start,2),flush=True)

start = monotonic()
for q,m,budget in [(8,16,6),(16,8,7),(8,32,12),(16,16,17),
                   (8,64,30),(16,32,38),(8,128,45),(16,64,45),
                   (8,256,38)]:
    if monotonic()-start>257:
        break
    run(q,m,budget)
```
