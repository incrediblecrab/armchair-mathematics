```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Minicard, Glucose4
from pysat.card import ITotalizer

# Only (0,8,1), r=1 remains. If a matching endpoint is an accepting
# singleton, fix its partner to zero. This yields the already unrestricted
# UNSAT profile (1,7,1) at the same cap, so all 16 such singletons reject.
# Permute triangle vertices to leave four possibilities at layer one.
deadline = monotonic()+265
@lru_cache(None)
def instance(R):
    n = 19
    xs = [sum(1<<i for i in C) for k in range(R+1)
          for C in combinations(range(n),k)]
    ids = {x:i for i,x in enumerate(xs,1)}
    stars = [[ids[y] for i in range(n) if (y:=x^(1<<i)) in ids] for x in xs]
    units = [-ids[0]] + [-ids[1<<i] for i in range(3,19)]
    units += [ids[(1<<i)|(1<<j)] for i,j in combinations(range(3),2)]
    units += [ids[3<<i] for i in range(3,19,2)]
    return xs,ids,stars,units

def permutations(k):
    for i,j in combinations(range(3),2):
        if (i<k)==(j<k):
            yield [(i,j)]
    for i in range(3,19,2):
        yield [(i,i+1)]
    for i,j in combinations(range(3,19,2),2):
        yield [(i,j),(i+1,j+1)]

def swap(x,perm):
    for i,j in perm:
        if ((x>>i)^(x>>j))&1:
            x ^= (1<<i)|(1<<j)
    return x

def lex_break(s,xs,ids,k,top):
    # All comparisons use the same global label-vector order. The largest
    # labeling in each orbit satisfies them simultaneously. For involutions
    # it suffices to compare only the first member of each transposed pair.
    for perm in permutations(k):
        prev = []
        for a,x in enumerate(xs,1):
            if x.bit_count()<2:
                continue
            if x.bit_count()>2:
                break
            b = ids[swap(x,perm)]
            if a>=b:
                continue
            s.add_clause(prev+[a,-b])
            top+=1
            s.add_clause(prev+[a,b,top])
            s.add_clause(prev+[-a,-b,top])
            prev = [-top]
    return top

def run(R,k,kind,sec):
    xs,ids,stars,units = instance(R)
    with (Minicard() if kind=="mc" else Glucose4()) as s:
        for l in units+[ids[1<<i]*(1 if i<k else -1) for i in range(3)]:
            s.add_clause([l])
        top=lex_break(s,xs,ids,k,len(xs))
        for v,N in enumerate(stars,1):
            if v%256==0 and monotonic()>deadline:
                return "budget"
            m=len(N)
            if m<=3:
                continue
            if m<=5:
                for A in combinations(N,4):
                    s.add_clause([v]+[-u for u in A])
                    s.add_clause([-v]+list(A))
            elif kind=="mc":
                s.add_atmost(N+[-v]*(m-3),m)
                s.add_atmost([-u for u in N]+[v]*(m-3),m)
            else:
                for lits,g in ((N,-v),([-u for u in N],v)):
                    with ITotalizer(lits=lits,ubound=3,top_id=top) as t:
                        top=t.top_id
                        s.append_formula(t.cnf.clauses)
                        s.add_clause([-g,-t.rhs[3]])
        timer=Timer(max(.02,min(sec,deadline-monotonic())),s.interrupt)
        timer.start()
        try:
            ok=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ok is None:
            return "timeout"
        if not ok:
            return "UNSAT"
        M={u for u in s.get_model() if u>0}
        assert all((abs(l) in M)==(l>0) for l in units)
        assert all(((ids[1<<i] in M)==(i<k)) for i in range(3))
        assert all(sum((u in M)!=(v in M) for u in N)<=3
                   for v,N in enumerate(stars,1))
        return "partial-SAT"

pending=set(range(4))
for R,kind,sec in [(4,"mc",9),(4,"tot",15),(5,"mc",18),(5,"tot",24)]:
    for k in sorted(pending):
        if monotonic()>deadline:
            break
        t=monotonic()
        z=run(R,k,kind,sec)
        print("radius",R,"triangle accepting singletons",k,kind,z,
              "seconds",round(monotonic()-t,2),flush=True)
        if z=="UNSAT":
            pending.remove(k)
    if not pending or monotonic()>deadline:
        break
print("unresolved triangle counts:",sorted(pending),flush=True)
```
