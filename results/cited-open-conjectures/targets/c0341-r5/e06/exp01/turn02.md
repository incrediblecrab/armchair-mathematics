```python
import os, pickle, time
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.optimize import linprog

work = "/tmp/dual_peeling_0m6pdpi8"
with open(os.path.join(work, "bank.pkl"), "rb") as fp:
    maps, bank, survivors = pickle.load(fp)

def branch_opt(E, L):
    n = 1 + max(max(e) for e in E)
    bits = ((np.arange(1 << n)[None, :] >> np.arange(n)[:, None]) & 1)
    # Mass 1 per vertex, total palette q. A two-step walk can replace
    # at most q-2 mass; one last odd step requires disjoint endpoints.
    N = 1 << n
    eq = np.zeros((n+1, N+1), dtype=int)
    eq[:n,:N] = bits
    eq[n,:N] = 1
    eq[n,N] = -1
    b = [1]*n + [0]
    ub = np.zeros((len(E)+1, N+1), dtype=int)
    rhs = []
    for i,((u,v),h) in enumerate(zip(E,L)):
        s = h//2
        ub[i,:N] = (1 if h%2 else -1) * bits[u] * bits[v]
        ub[i,N] = -s
        rhs.append(-2*s - int(h%2 == 0))
    ub[-1,N] = -1
    rhs.append(-2)
    obj = [0]*N + [1]
    sol = linprog(obj,A_eq=eq,b_eq=b,A_ub=ub,b_ub=rhs,bounds=(0,None),method="highs")
    assert sol.success, sol.message

    def rat(x):
        return [Q(float(v)).limit_denominator(100000) for v in x]
    def integers(x):
        t = lcm(*(v.denominator for v in x))
        return t, np.array([int(t*v) for v in x],dtype=object)
    x = rat(sol.x)
    t,xx = integers(x)
    assert min(xx)>=0 and list(eq @ xx)==[t*v for v in b]
    assert all(a<=t*v for a,v in zip(ub @ xx,rhs))
    dual = rat(sol.eqlin.marginals) + rat(sol.ineqlin.marginals)
    d,yy = integers(dual)
    assert max(yy[n+1:])<=0
    z = eq.T @ yy[:n+1] + ub.T @ yy[n+1:]
    assert all(a<=d*v for a,v in zip(z,obj))
    assert Q(sum(a*int(v) for a,v in zip(b+rhs,yy)),d) == x[-1]
    return x[-1],t,[(i,int(v)) for i,v in enumerate(xx[:-1]) if v]

for f in (4,6):
    for (ff,g),rows in sorted(survivors.items()):
        if ff!=f or not rows:
            continue
        hist = Counter()
        top = None
        for j,L in rows:
            E = bank[f][j][0]
            val,t,mass = branch_opt(E,L)
            assert val <= Q(2*(g//2-1)+1,g//2-1)
            hist[val] += 1
            if top is None or val>top[0]:
                top = (val,j,L,t,mass)
        print("f,g",f,g,"exact fractional optima",[(str(v),hist[v]) for v in sorted(hist)])
        print("max: optimum,core,L,denominator,branch pattern multiplicities",top,flush=True)

# Check the smaller degrees on which peeling from (8,11) depends,
# independently of the earlier eight-face coloring log.
def unpeelables(f,g):
    rows = []
    tried = 0
    for j,(E,D,M,R) in enumerate(bank[f]):
        if g>2*f-5 or (g==2*f-5 and len(M)!=g):
            continue
        distinct = set()
        for S in combinations(range(len(M)),g):
            tried += 1
            once = twice = 0
            for i in S:
                twice |= once & R[i]
                once |= R[i]
            if any(r & ~twice == 0 for r in R):
                continue
            L = tuple(sum((M[i] >> e)&1 for i in S) for e in range(len(E)))
            distinct.add(L)
        rows.extend((j,L) for L in sorted(distinct))
    print("f,g,matching subsets,unpeelables,cores",f,g,tried,len(rows),
          len({j for j,L in rows}),flush=True)
    return rows

for g in (5,7,9):
    survivors[8,g] = unpeelables(8,g)
with open(os.path.join(work,"all_survivors.pkl"),"wb") as fp:
    pickle.dump(survivors,fp)
```
