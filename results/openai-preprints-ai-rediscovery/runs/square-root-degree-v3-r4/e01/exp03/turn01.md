```python
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Solver

U = range(64)
w = [3**(6-t.bit_count()) for t in U]
TRUE = 65
clauses = [[TRUE]]
nextvar = TRUE

def mux(x, hi, lo):
    global nextvar
    if hi == lo:
        return hi
    if (hi, lo) == (TRUE, -TRUE):
        return x
    if (hi, lo) == (-TRUE, TRUE):
        return -x
    nextvar += 1
    y = nextvar
    clauses.extend([[-y, -x, hi], [-y, x, lo], [y, -x, -hi], [y, x, -lo]])
    return y

def constrain(terms, budget, equality):
    terms = sorted(((v,a) for v,a in terms if a), key=lambda p:-p[1])
    rem = [0]*(len(terms)+1)
    for i in reversed(range(len(terms))):
        rem[i] = rem[i+1]+terms[i][1]
    @lru_cache(None)
    def rec(i, b):
        if b < 0 or (equality and rem[i] < b):
            return -TRUE
        if rem[i] <= b:
            return TRUE
        v, a = terms[i]
        return mux(v, rec(i+1, b-a), rec(i+1, b))
    clauses.append([rec(0,budget)])
    rec.cache_clear()

constrain([(t+1,w[t]) for t in U], 1024, True)
# Each fourth difference vanishes on each face: 8 positive and 8 negative terms.
for coords in combinations(range(6),4):
    mask = sum(1<<j for j in coords)
    for base in U:
        if base & mask:
            continue
        constrain([((t+1 if (t&mask).bit_count()%2==0 else -(t+1)),1)
                   for t in U if (t & ~mask)==base], 8, True)

baseclauses = len(clauses)
basevar = nextvar
for k in range(7):
    del clauses[baseclauses:]
    nextvar = basevar
    eps = [-1]*k+[1]*(6-k)
    a = [4*sum(eps[j] for j in range(6) if t>>j&1)-sum(eps) for t in U]
    # At exact mass 1024, 3 * signed derivative equals c*1024 +
    # sum_{a>c} w*(a-c) minus the weighted cost of disagreements with the cutoff.
    ub,c = min((c*1024+sum(w[t]*max(0,a[t]-c) for t in U),c) for c in set(a))
    slack = (ub-3*1774)//4
    if slack < 0:
        print(k, "excluded by cutoff alone", ub, "/3")
        continue
    constrain([((-(t+1) if a[t]>c else t+1), w[t]*abs(a[t]-c)//4)
               for t in U], slack, False)
    # Relabel within each sign class so singleton truth values are nonincreasing.
    for j in range(5):
        if eps[j]==eps[j+1]:
            clauses.append([(1<<j)+1,-((1<<(j+1))+1)])
    with Solver(name='g4', bootstrap_with=clauses) as solver:
        solver.conf_budget(60000)
        res = solver.solve_limited()
        print(k, "cutoff", c, "slack", slack, "SAT", res, solver.accum_stats(), flush=True)
        if res:
            pos = set(solver.get_model())
            g = [int(t+1 in pos) for t in U]
            B = [sum(3**(5-t.bit_count())*(g[t|(1<<i)]-g[t])
                     for t in U if not t>>i&1) for i in range(6)]
            assert sum(w[t]*g[t] for t in U)==1024 and sum(x*y for x,y in zip(eps,B))>=1774
            assert all(sum((-1)**((s^t).bit_count())*g[t] for t in U if t&s==t)==0
                       for s in U if s.bit_count()>3)
            print("support", [t for t in U if g[t]], "B", B, flush=True)
```
