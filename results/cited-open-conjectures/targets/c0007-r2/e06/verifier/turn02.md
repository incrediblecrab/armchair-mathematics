```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def formula(n,k,cap=None):
    v = IDPool()
    V = range(n)
    E = list(combinations(V,2))
    x = {e:v.id(('red',e)) for e in E}
    F = [[-x[e] for e in combinations(S,2)] for S in combinations(V,k)]
    # t is the number of edges already traversed outside the current edge.
    # p[t,i,j] says such a prefix is available for the candidate edge i,j.
    # A shorter candidate in the same column (row) inherits availability.
    for t in range(1,5):
        for i,j in E:
            p = v.id((t,i,j))
            u,w = (i-1,j) if t%2 else (i,j+1)
            if u<0 or w>=n:
                F.append([-p])
                continue
            F.append([-v.id((t,u,w)),p])
            F.append(([x[u,w],p] if t==1 else
                      [-v.id((t-1,u,w)),x[u,w],p]))
    for i,j in E:
        F.append([-v.id((4,i,j)),x[i,j]])
    if cap is not None:
        for i in V:
            inc = [x[e] for e in E if i in e]
            F += CardEnc.atmost(inc,cap,vpool=v,encoding=EncType.totalizer).clauses
    return E,x,F

def counts(n,R,k):
    return (sum(all(e in R for e in combinations(S,2))
                for S in combinations(range(n),k)),
            sum(not any(e in R for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(n),6)))

E,x,F=formula(12,3)
t0=monotonic()
hist=Counter()
complete=False
with Solver(name='cadical195',bootstrap_with=F) as s:
    while monotonic()-t0 < 20 and sum(hist.values())<30000:
        if not s.solve():
            complete=True
            break
        m=set(s.get_model())
        R={e for e in E if x[e] in m}
        if not hist: assert counts(12,R,3)==(0,0)
        hist[len(R)]+=1
        s.add_clause([(-x[e] if e in R else x[e]) for e in E])
print("12-model histogram by red size",sorted(hist.items()),"exhaustive",complete,flush=True)

for n,k,cap,budget in [(19,4,12,220000),(25,5,None,30000)]:
    E,x,F=formula(n,k,cap)
    t0=monotonic()
    with Solver(name='cadical195',bootstrap_with=F) as s:
        s.conf_budget(budget)
        ok=s.solve_limited()
        print("instance",n,k,cap,len(F),"status",ok,"seconds",monotonic()-t0,flush=True)
        if ok:
            m=set(s.get_model())
            R={e for e in E if x[e] in m}
            print("red mask, lexicographic lsb-first:",hex(sum(1<<i for i,e in enumerate(E) if e in R)),
                  "counts:",counts(n,R,k), flush=True)
```
