```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Realize GF(2)^5 as the even-weight vectors in GF(2)^6.
# The six heavy hyperplanes are the coordinate kernels, so S_6
# suffices to classify deletions relative to the forced profile.
pts = [x for x in range(1,64) if x.bit_count()%2==0]
def spanadd(A,x):
    return A | sum(1<<(x^y) for y in range(64) if A>>y&1)
lev=[{1}]
for k in range(5):
    lev.append({spanadd(A,x) for A in lev[-1] for x in pts if not A>>x&1})
lev=list(map(sorted,lev))
flats=sum(lev,[])
rk={A:k for k,L in enumerate(lev) for A in L}
def sub(A,B): return A&B==A
def ker(n): return sum(1<<x for x in [0]+pts if (x&n).bit_count()%2==0)
H=[ker(1<<i) for i in range(6)]
M={ker((1<<i)|(1<<j)) for i,j in combinations(range(6),2)}
R={h&k for h,k in combinations(H,2)}
z={A:6 if rk[A]==5 else 4 if A in H else 2 if A in M|R else 0 for A in flats}
P=[]
for p in permutations(range(6)):
    P.append({x:sum(1<<p[j] for j in range(6) if x>>j&1) for x in pts})
todo={tuple(d) for s in range(4) for d in combinations(pts,s)}
reps=[]
while todo:
    d=min(todo,key=lambda t:(len(t),t))
    orbit={tuple(sorted(p[x] for x in d)) for p in P}
    reps.append((d,len(orbit)))
    todo-=orbit
print("Canonical-profile deletion orbit counts:",sorted(Counter(len(d) for d,n in reps).items()),flush=True)

# For each full interval collect atoms; all rows with positive demand
# have rank >=3 and therefore survive every deletion. The test only
# changes if a whole quotient atom loses all its ground elements.
systems=[]
for A in flats:
    if rk[A]==5: continue
    ats=[C for C in lev[rk[A]+1] if sub(A,C)]
    for B in flats:
        if A==B or not sub(A,B): continue
        atom=[C for C in ats if sub(C,B)]
        gs=[G for G in flats if A!=G!=B and sub(A,G) and sub(G,B) and z[G]>z[A]]
        rows=[sum(1<<i for i,C in enumerate(atom) if sub(C,G)) for G in gs]
        systems.append((A,B,tuple(C^A for C in atom),tuple(zip(rows,[z[G]-z[A] for G in gs])),z[B]-z[A]))
def exact_cover(rows,total,n):
    if not rows: return True
    mask=(1<<n)-1
    if all(r.bit_count()*total>=d*n for r,d in rows): return True
    if any(not r for r,d in rows): return False
    m=np.array([[(r>>i)&1 for i in range(n)] for r,d in rows])
    ds=np.array([d for r,d in rows])
    s=linprog(np.ones(n),A_ub=-m,b_ub=-ds,bounds=(0,None),method="highs")
    assert s.success
    if s.fun<=total+1e-8:
        q=[F(float(x)).limit_denominator(10000) for x in s.x]
        assert min(q)>=0 and sum(q)<=total
        assert all(sum(x for i,x in enumerate(q) if r>>i&1)>=d for r,d in rows)
        return True
    q=[F(-float(x)).limit_denominator(10000) for x in s.ineqlin.marginals]
    assert min(q)>=0 and sum(x*d for x,(_,d) in zip(q,rows))>total
    assert all(sum(x for x,(r,d) in zip(q,rows) if r>>i&1)<=1 for i in range(n))
    return False

# If a lower-rank flat loses rank it is not the span of a restriction
# flat; exclude it as an endpoint. Its proper lower-rank rows had no
# positive height and do not enter any covering system.
from functools import lru_cache
@lru_cache(None)
def survives(A,deleted):
    if rk[A]>=3: return True
    V=1
    for x in pts:
        if (A&~deleted)>>x&1 and not V>>x&1: V=spanadd(V,x)
    return A==V
@lru_cache(None)
def test(j,lost):
    A,B,atom,rows,total=systems[j]
    keep=[i for i in range(len(atom)) if not lost>>i&1]
    assert keep
    new=tuple((sum(1<<t for t,i in enumerate(keep) if r>>i&1),d) for r,d in rows)
    return exact_cover(new,total,len(keep))

stats=Counter()
rankfail=Counter()
examples={}
for tup,norb in reps:
    deleted=sum(1<<x for x in tup)
    fails=[]
    for j,(A,B,atom,rows,total) in enumerate(systems):
        if not survives(A,deleted) or not survives(B,deleted): continue
        lost=sum(1<<i for i,C in enumerate(atom) if not C&~deleted)
        if not test(j,lost): fails.append((rk[A],rk[B]))
    key=(len(tup),len(fails)==0)
    stats[key]+=norb
    if fails:
        rankfail.update({k:v*norb for k,v in Counter(fails).items()})
        examples.setdefault(len(tup),(tup,sorted(Counter(fails).items())))
print("Labeled deletions: (size,canonical profile nef) -> count",sorted(stats.items()))
print("Failed rank pairs over all labeled deletions:",sorted(rankfail.items()))
print("First failed representatives (6-bit even-vector labels):",examples)
print("Distinct interval systems exactly decided:",test.cache_info().currsize)
```
