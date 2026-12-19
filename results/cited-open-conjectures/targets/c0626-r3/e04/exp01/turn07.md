```python
from itertools import product, permutations
from functools import lru_cache
import time
import numpy as np
from math import comb
from pysat.card import ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Find the sharp mass threshold on ANY three columns of the 4x6 table.
# No restriction on the other columns or on support size. This also applies
# to nonvertex 13-cell tables not confined to their three heaviest columns.
# For sharpness within the selected rectangle, independent simplex labels
# make divisibility of every row and column margin necessary as well.
start = time.monotonic()
pool = IDPool()
sat = Cadical195()
bits = [[tuple(pool.id() for _ in range(8)) for j in range(3)] for i in range(4)]
for row in bits:
    for b in row:
        for u,v in zip(b,b[1:]):
            sat.add_clause([-v,u])
flat = tuple(z for row in bits for b in row for z in b)

@lru_cache(None)
def unary(lits):
    if len(lits)<=1:
        return lits
    with ITotalizer(lits=lits,ubound=len(lits)-1,top_id=pool.top) as t:
        pool.top=t.top_id
        sat.append_formula(t.cnf.clauses)
        return tuple(t.rhs)

@lru_cache(None)
def rect(I,J):
    return tuple(z for i in range(4) if I>>i&1
                 for j in range(3) if J>>j&1 for z in bits[i][j])

# Independent row and column permutations can order both sets of totals.
def descending(A,B):
    ua,ub = unary(tuple(-v for v in A)),unary(B)
    for k in range(1,len(B)+1):
        sat.add_clause([-ub[k-1],-ua[len(A)-k]])
for i in range(3):
    descending(rect(1<<i,7),rect(2<<i,7))
for j in range(2):
    descending(rect(15,1<<j),rect(15,2<<j))

rs = [tuple(9*v for v in r) for r in product(range(3),repeat=4) if sum(r)==5]
cs = [tuple(9*v for v in c) for c in product(range(4),repeat=3) if sum(c)==5]
pairs = list(product(rs,cs))
def cuts(r,c):
    for I,J in product(range(1,16),range(1,8)):
        n = sum(v for i,v in enumerate(r) if I>>i&1)+sum(v for j,v in enumerate(c) if J>>j&1)-45
        if n>0:
            yield I,J,n

def witness(x,r,c):
    # Independent bounded subset DP, also extracting an actual selection.
    @lru_cache(None)
    def dp(j,rem):
        if j==3:
            return () if not any(rem) else None
        for a,b,d in product(*(range(1+min(rem[i],x[i][j])) for i in range(3))):
            v = a,b,d,c[j]-a-b-d
            if not 0<=v[3]<=min(rem[3],x[3][j]):
                continue
            tail = dp(j+1,tuple(h-k for h,k in zip(rem,v)))
            if tail is not None:
                return (v,)+tail
        return None
    return dp(0,r)

learned=set()
def block(r,c):
    if (r,c) in learned:
        return
    learned.add((r,c))
    disj=[]
    for I,J,n in cuts(r,c):
        b=rect(I,J)
        if n>len(b):
            return
        disj.append(-unary(b)[n-1])
    sat.add_clause(disj)

def indexed(x):
    # Independent exact indexed count for simplex labels, by columns.
    # Row 3 is forced mod 9 by the other rows and total length.
    f = np.zeros((6,9,9,9),dtype=object)
    f[0,0,0,0]=1
    for j in range(3):
        g=np.zeros_like(f)
        for v in product(*(range(x[i][j]+1) for i in range(4))):
            n=sum(v)
            if n%9 or n>45:
                continue
            k=n//9
            a=1
            for i in range(4):
                a*=comb(x[i][j],v[i])
            g[k:] += a*np.roll(f[:6-k],v[:3],axis=(1,2,3))
        f=g
    return int(f[5,0,0,0])

# The all-17 row-total example has no 45-hit (four capped margins of 9).
best = [[8,8,1] for _ in range(4)]
lo,hi=68,96
deficits=unary(tuple(-v for v in flat))
proposals=0
while lo<hi and time.monotonic()-start<225:
    L=(lo+hi+1)//2
    sat.conf_budget(15000)
    ans=sat.solve_limited(assumptions=[-deficits[96-L]])
    if ans is None:
        continue
    if not ans:
        hi=L-1
        print("UNSAT at mass >=",L,"bounds",lo,hi,"learned pairs",len(learned),flush=True)
        continue
    model=set(sat.get_model())
    x=[[sum(z in model for z in b) for b in row] for row in bits]
    mass=sum(map(sum,x))
    assert mass>=L
    proposals+=1
    xx=np.array(x)
    cap={(I,J):sum(x[i][j] for i in range(4) if I>>i&1
                             for j in range(3) if J>>j&1)
         for I in range(1,16) for J in range(1,8)}
    p=next(((r,c) for r,c in pairs if all(cap[I,J]>=n for I,J,n in cuts(r,c))),None)
    if p is None:
        lo,best=mass,x
        print("new attainable avoiding mass",lo,"table",best,flush=True)
    else:
        r,c=p
        assert p not in learned
        y=witness(x,r,c)
        assert y is not None
        for rr in set(permutations(r)):
            for cc in set(permutations(c)):
                block(rr,cc)
        if proposals==1:
            print("first proposed table",x,"DP selection by columns",y,flush=True)
sat.delete()
n=indexed(best)
assert n==0
print("exact indexed N45 of largest miss found",n,"mass",lo,"table",best,
      "upper bound on avoiding mass",hi,"master proposals",proposals,
      "learned margin pairs",len(learned),"of",len(pairs))
print("Any original 85-table with its three heaviest columns totaling at least",
      hi+1,"is excluded for all additive labels.",
      "Threshold sharp on the rectangle:" ,lo==hi)
```
