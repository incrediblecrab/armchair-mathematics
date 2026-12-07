```python
from itertools import combinations
from math import comb
from pysat.solvers import Solver
import time

def instance(n, k):
    V = range(n)
    edges = list(combinations(V, 2))
    ix = {e:i for i,e in enumerate(edges, 1)}
    neg = [[-ix[e] for e in combinations(S, 2)] for S in combinations(V, k)]
    path = (0,5,1,4,2,3)
    pos = [[ix[tuple(sorted((S[p], S[q])))] for p,q in zip(path,path[1:])]
           for S in combinations(V, 6)]
    return edges, neg, pos

def check(n, red, k):
    return (sum(all(e in red for e in combinations(s,2))
                for s in combinations(range(n),k)),
            sum(all(tuple(sorted(e)) not in red for e in
                    zip((a,f,b,e1,c),(f,b,e1,c,d)))
                for a,b,c,d,e1,f in combinations(range(n),6)))

edges, neg, pos = instance(12,3)
with Solver(name='cadical195', bootstrap_with=neg+pos) as s:
    assert s.solve()
    red12 = {e for i,e in enumerate(edges,1) if s.get_model()[i-1]>0}
print("12 vertices, red edges (zero-based):",sorted(red12))
print("12 counts:", check(12,red12,3))
red24 = {(u,v) for u,v in combinations(range(24),2)
         if u//12 != v//12 or (u%12,v%12) in red12}
print("independent 24-vertex witness counts:",check(24,red24,5),flush=True)

for n,k in [(13,3),(19,4),(25,5)]:
    edges, neg, pos = instance(n,k)
    print("instance:",n,k,len(edges),len(neg),len(pos),flush=True)
    with Solver(name='cadical195',bootstrap_with=neg+pos) as s:
        s.conf_budget({13:50000,19:20000,25:10000}[n])
        res=s.solve_limited()
        print("SAT status (None=unknown):",res,s.accum_stats(),flush=True)
        if res is True:
            red = {e for (i,e),v in zip(enumerate(edges,1),s.get_model()) if v>0}
            print("red:",sorted(red),"counts:",check(n,red,k),flush=True)
```
