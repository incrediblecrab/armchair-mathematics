```python
from itertools import combinations
from functools import reduce
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import ITotalizer

start = monotonic()
reps = [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,4,6),(0,2,4,5),(1,2,3,4)]
edges = [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7)]
adj = [[v for u,v in edges if u==i]+[u for u,v in edges if v==i] for i in range(8)]
todo = [tuple(int(i==j) for i in range(8)) for j in range(8)]
roots = set(todo)
while todo:
    a = todo.pop()
    for i,nb in enumerate(adj):
        b = a[:i]+(sum(a[j] for j in nb)-a[i],)+a[i+1:]
        if b not in roots:
            roots.add(b)
            todo.append(b)
assert len(roots)==240

def prim(v):
    v=tuple(map(int,v))
    g=reduce(gcd,v,0)
    if not g: return ()
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)

def host(J):
    F=sorted({prim(a[i] for i in range(8) if i not in J) for a in roots}-{()})
    A=np.array(F,dtype=np.int64)
    ij=np.array(list(combinations(range(len(F)),2)))
    a,b=A[ij].transpose(1,0,2)
    wedge=np.array([a[:,i]*b[:,j]-a[:,j]*b[:,i] for i,j in combinations(range(4),2)]).T
    lines={}
    for pair,v in zip(ij.tolist(),wedge):
        lines.setdefault(prim(v),set()).update(pair)
    ijk=np.array(list(combinations(range(len(F)),3)))
    a,b,c=A[ijk].transpose(1,0,2)
    def det(i,j,k):
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])-
                a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])+
                a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    ker=np.array([(-1)**l*det(*(j for j in range(4) if j!=l)) for l in range(4)]).T
    rays=sorted({prim(v) for v in ker}-{()})
    planes=[tuple(map(int,np.flatnonzero(A@v==0))) for v in rays]
    return F, sorted(tuple(sorted(l)) for l in lines.values()), sorted(planes)

# Find large nice examples for a direct, all-base region-poset check.
# Fixing singleton 0 here is ONLY for choosing examples. The all-unsafe
# exclusion above did not fix the singleton without covering its orbit.
for k,J in enumerate(reps):
    F,L,P=host(J)
    n=len(F)
    p=0
    with Solver(name="cadical195") as s:
        pool=iter(range(1,10000000))
        var=lambda: next(pool)
        def amo(row):
            for a,b in combinations(row,2):
                s.add_clause([-a,-b])
        def present(row):
            u=var()
            s.add_clause([-u]+row)
            for a in row: s.add_clause([-a,u])
            return u
        x=[[] if i==p else [var() for c in range(3)] for i in range(n)]
        z=[present(row) if row else None for row in x]
        for row in x: amo(row)
        for c in range(3):
            s.add_clause([row[c] for row in x if row])
            if c:
                for i,row in enumerate(x):
                    if row: s.add_clause([-row[c]]+[r[c-1] for r in x[:i] if r])
        for rank,flats in [(2,L),(3,P)]:
            for H in flats:
                rows=[[x[i][c] for i in H if i!=p] for c in range(3)]
                u=[present(row) for row in rows]
                for comb in combinations(u,rank+1-int(p in H)):
                    s.add_clause([-a for a in comb])
                if p in H: continue
                single=[]
                for c,row in enumerate(rows):
                    t=var()
                    single.append(t)
                    s.add_clause([-t,u[c]])
                    for a,b in combinations(row,2):
                        s.add_clause([-t,-a,-b])
                for a in u: s.add_clause([-a]+single)

        best=None
        lo,hi=4,n+1
        with ITotalizer(lits=[-v for v in z if v is not None],ubound=n-1,top_id=var()) as card:
            s.append_formula(card.cnf.clauses)
            while lo<hi:
                want=(lo+hi)//2
                s.conf_budget(180000)
                res=s.solve_limited(assumptions=[-card.rhs[n-want]])
                if res is None:
                    print("optimization budget",k,want,flush=True)
                    break
                if not res:
                    hi=want
                    continue
                model=set(s.get_model())
                B=[[p]]+[[i for i,row in enumerate(x) if row and row[c] in model] for c in range(3)]
                size=sum(map(len,B))
                assert size>=want and all(B)
                for r,flats in [(2,L),(3,P)]:
                    for H in flats:
                        counts=[len(set(b).intersection(H)) for b in B]
                        assert sum(m>0 for m in counts)<=r and (not any(counts) or 1 in counts)
                best=B
                lo=size+1
        print("host",k,"nice blocks",best,"size",sum(map(len,best)) if best else None,
              "fixed-singleton upper bound",hi-1,"seconds",round(monotonic()-start,2),flush=True)
```
