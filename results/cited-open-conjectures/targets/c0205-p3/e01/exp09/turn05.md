```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Extend the counter-rotating search to unbounded repetition count t.
# A template has period p and signed chord displacements in [-b,b].
# Use m=pt>2b so these displacements are unambiguous.
#
# Pumping bound: in a cyclic L,S,R labeling of cost <=2 respecting the
# two fixed rail cycles, the pair of column labels changes at <=6 bonds.
# On a rail with s>0 separators, <=2s bonds touch S, and each of the <=s
# remaining paths changes between L and R at most once. With s=0 the
# rail is constant. Mark both endpoints of the one exceptional heavy arc.
# If m>8*(p+2b), there is a constant run of p+2b columns avoiding both
# marks (union bound over starts). It contains a whole period with b
# columns of padding on each side. Insert or excise p constant columns:
# each new arc constraint is a translate of a respected constraint in
# that window. Nonempty sides persist because of the padding. A constant
# run of this length cannot contain S, since the total cost is <=2.
# The exceptional occurrence, if present, retains its phase and offset.
# Thus intact and each single-arc-deleted cut predicate stabilize at T.
# Different witnesses can be pumped at different places.

def indices(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x ^= z

def scope(p,t,b,seconds):
    m,n = p*t,2*p*t
    assert m>2*b and b>=1
    needed = (3+t-1)//t
    if needed>p-1:
        return 'UNSAT'
    end = monotonic()+seconds
    pool = IDPool()
    fixed = {(i,(i+1)%m) for i in range(m)}
    fixed.update((m+i,m+(i-1)%m) for i in range(m))
    fixed.update((i,m+i) for i in range(m))
    var,orbit,rep = {},{},{}
    for s in range(2):
        for i in range(p):
            u = s*m+i
            for h in range(2):
                for d in range(-b,b+1):
                    v = h*m+(i+d)%m
                    if u==v or (u,v) in fixed:
                        continue
                    # A switched edge inside one phase makes a cycle in
                    # the finite lift after contracting the fixed matching.
                    if s==0 and h==1 and d%p==0:
                        continue
                    a = pool.id()
                    rep[a] = (u,v)
                    orbit[a] = [(s*m+i+j,h*m+(i+d+j)%m) for j in range(0,m,p)]
                    for e in orbit[a]:
                        assert e not in var
                        var[e] = a
    ids = set(orbit)
    sw = [a for a,(u,v) in rep.items() if u<m<=v]
    first = [a for a in sw if rep[a][0]==0]
    if not first or len(sw)<needed:
        return 'UNSAT'
    cnf = []
    for u in list(range(p))+list(range(m,m+p)):
        for row in ([var[u,v] for v in range(n) if (u,v) in var],
                    [var[v,u] for v in range(n) if (v,u) in var]):
            if len(row)<2:
                return 'UNSAT'
            assert len(row)==len(set(row))
            cnf.extend(CardEnc.equals(row,2,vpool=pool).clauses)
    # A finite cover of a quotient multigraph with a cycle has a cycle.
    # Hence a minimal graph has <=p-1 switch orbits by the heavy forest
    # theorem. The reverse cross count equals the switched cross count.
    cnf.extend(CardEnc.atleast(sw,needed,vpool=pool).clauses)
    cnf.extend(CardEnc.atmost(sw,p-1,vpool=pool).clauses)
    cnf.append(first)  # translate the template to put a switch at column 0

    def cutvars(g):
        L,R,S = ([pool.id() for _ in range(n)] for _ in range(3))
        for l,r,s in zip(L,R,S):
            g.append_formula([[l,r,s],[-l,-r],[-l,-s],[-r,-s]])
        # Necessary for a heavy critical arc: if a rail has no S, it
        # is monochromatic. Its matching then leaves <=1 vertex on the
        # opposite cut side, impossible at the surplus endpoint degree.
        for side in (S[:m],S[m:]):
            g.append_formula(CardEnc.equals(side,1,vpool=pool).clauses)
        return L,R

    def obligation(g,a):
        e = (-(a+1),m-(a+1)) if a<0 else rep[a]
        L,R = cutvars(g)
        guard = [] if a<0 else [-a]
        g.add_clause(guard+[L[e[0]]])
        g.add_clause(guard+[R[e[1]]])
        g.add_clause(guard+[l for i,l in enumerate(L) if i!=e[0]])
        g.add_clause(guard+[r for i,r in enumerate(R) if i!=e[1]])
        for u,v in fixed:
            if (u,v)!=e:
                g.add_clause([-L[u],-R[v]])
        for (u,v),x in var.items():
            if (u,v)!=e:
                g.add_clause([-x,-L[u],-R[v]])

    def one_switch(g):
        # A necessary cut for at least one actual switch from A_0.
        L,R = cutvars(g)
        sel = {rep[a]:pool.id() for a in first}
        g.add_clause(list(sel.values()))
        g.add_clause([L[0]])
        g.add_clause(L[m:])
        g.add_clause(R[:m])
        for (u,v),x in sel.items():
            g.add_clause([-x,R[v]])
            g.add_clause([-x,var[u,v]])
        g.append_formula(CardEnc.atmost(list(sel.values()),1,vpool=pool).clauses)
        for u,v in fixed:
            g.add_clause([-L[u],-R[v]])
        for (u,v),a in var.items():
            extra = [sel[u,v]] if (u,v) in sel else []
            g.add_clause([-a,-L[u],-R[v]]+extra)

    def reach(adj,seed,live):
        seen = front = seed
        while front:
            q = 0
            for u in indices(front):
                q |= adj[u]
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
        assert all((inc[u].bit_count(),out[u].bit_count())==
                   ((3,4) if u<m else (4,3)) for u in range(n))
        V = (1<<n)-1
        sets = [sum(1<<j for j in J) for k in range(3)
                for J in combinations(range(n),k)]
        for S in sets:
            live = V^S
            seed = live & -live
            for adj in (out,inc):
                seen = reach(adj,seed,live)
                if seen!=live:
                    L,R = (seen,live^seen) if adj is out else (live^seen,seen)
                    return {a for (u,v),a in var.items() if (L>>u)&(R>>v)&1},[],None
        cuts,missing = {},[]
        for a in [-i-1 for i in range(p)]+[a for a in sw if a in active]:
            u,v = (-(a+1),m-(a+1)) if a<0 else rep[a]
            out[u] ^= 1<<v
            for S in sets:
                if S & ((1<<u)|(1<<v)):
                    continue
                L = reach(out,1<<u,V^S)
                if not L & (1<<v):
                    R = V^(L|S)
                    assert [(x,y) for x,y in E if (L>>x)&(R>>y)&1]==[(u,v)]
                    cuts[u,v] = list(indices(L)),list(indices(S)),list(indices(R))
                    break
            else:
                missing.append(a)
            out[u] ^= 1<<v
        return None,missing,(E,cuts)

    with Glucose4(bootstrap_with=cnf) as g:
        one_switch(g)
        encoded = set()
        while True:
            left = end-monotonic()
            if left<=0:
                return 'UNKNOWN'
            timer = Timer(left,g.interrupt)
            timer.start()
            try:
                sat = g.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                g.clear_interrupt()
            if sat is not True:
                return 'UNSAT' if sat is False else 'UNKNOWN'
            active = ids.intersection(g.get_model())
            block,missing,data = audit(active)
            if block is not None:
                g.add_clause(sorted(block))
            elif missing:
                assert not encoded.intersection(missing)
                for a in missing:
                    obligation(g,a)
                encoded.update(missing)
            else:
                E,cuts = data
                print("PASS p,t,b",p,t,b,"arcs",sorted(E),
                      "intact strong for all |S|<=2; heavy reps (arc:L,S,R)",cuts,
                      "nonheavy arcs have tight tail or tight head",flush=True)
                raise SystemExit

start = monotonic()
for p,b,per_scope in [(2,2,4),(3,2,4),(2,3,4),(4,2,4),(3,3,4)]:
    lo = max((2*b)//p+1,(3+p-1)//p)
    T = 8*(p+2*b)//p+1
    status = {}
    # The first scope alone classifies the entire infinite tail if UNSAT.
    for t in [T]+list(range(lo,T)):
        left = 255-(monotonic()-start)
        if left<1:
            break
        status[t] = scope(p,t,b,min(left,per_scope))
        if t==T:
            print("stable tail p,b,t>=T",p,b,T,status[t],flush=True)
    print("p,b",p,b,"finite UNSAT t",[t for t in sorted(status) if status[t]=='UNSAT' and t<T],
          "UNKNOWN t",[t for t in sorted(status) if status[t]=='UNKNOWN'],
          "not run",sorted(set(range(lo,T+1))-set(status)),flush=True)
    if monotonic()-start>=254:
        break
```
