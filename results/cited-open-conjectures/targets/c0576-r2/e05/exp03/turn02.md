```python
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from collections import defaultdict, Counter
from math import ceil
import numpy as np
from scipy.optimize import linprog

# Find the sharp minimum after the remaining nefness tests, not just [L,E].
T = 7
def sub(x,y):
    return x & y == x
def wing(q,o):
    P = {(x,y):1 << (o+q*x+y) for x,y in product(range(q),repeat=2)}
    W = T | sum(P.values())
    F = {0:0,W:3,T:2,**{1<<j:1 for j in range(W.bit_length()) if W>>j&1}}
    for d in range(q+1):
        for j in range(q):
            F[(1<<d if d<3 else 0) | sum(p for (x,y),p in P.items()
                if (y,x,y-x,y+x)[d]%q==j)] = 2
    return P,W,F
p,U,fu = wing(2,3)
q,W,fw = wing(3,7)
E = U|W
rank = {i|j:r+s-min(2,(i&T).bit_count()) for i,r in fu.items()
        for j,s in fw.items() if i&T==j&T}
P,L,H = [sorted(f for f in rank if rank[f]==r) for r in (1,2,3)]
M = [p[v]|q[v] for v in p]
special = {h for h in H if sum(sub(m,h) for m in M)==2}
typ = [0 if l==T else 1 if sub(l,U) else (2 if l&T else 3) if sub(l,W)
       else 4 if l in M else 5 for l in L]
I = np.array([[int(sub(l,h)) for l in L] for h in H], dtype=np.int64)
k = I.sum(axis=0)

@lru_cache(None)
def optimum(n,rows):
    if not rows:
        return Fraction(0)
    A = np.array([[(mask>>j)&1 for j in range(n)] for mask,v in rows],dtype=int)
    rhs = [v for mask,v in rows]
    s = linprog(np.ones(n),A_ub=-A,b_ub=-np.array(rhs),bounds=(0,None),method="highs")
    assert s.success, s.message
    rat = lambda v:Fraction(float(v)).limit_denominator(100000)
    x = list(map(rat,s.x))
    y = list(map(rat,-s.ineqlin.marginals))
    assert min(x)>=0 and min(y)>=0
    assert all(sum(x[j] for j in range(n) if mask>>j&1)>=v for mask,v in rows)
    assert all(sum(w for (mask,v),w in zip(rows,y) if mask>>j&1)<=1 for j in range(n))
    assert sum(x)==sum(w*v for (mask,v),w in zip(rows,y))
    return sum(x)

# Work on the atoms of each interval. For rank difference >=2 their
# masses have nonnegative lower bounds, since the profiles are monotone.
# Every intermediate flat is a union of atoms modulo the lower endpoint.
intervals = {}
for A in rank:
    for B in rank:
        if A==B or not sub(A,B):
            continue
        mid = sorted(f for f in rank if f not in (A,B) and sub(A,f) and sub(f,B))
        atoms = [f for f in mid if rank[f]==rank[A]+1] or [B]
        assert sum(f^A for f in atoms)==B^A
        intervals[A,B] = (len(atoms),[(f,sum(1<<j for j,t in enumerate(atoms) if sub(t,f)))
                                      for f in mid])
local = []
for h in H:
    n,rows = intervals[0,h]
    local.append((n,[(L.index(f),mask) for f,mask in rows if rank[f]==2]))
slack = list(product(range(4),range(4),range(3),range(3,6)))
raises = np.array([[u*(h==U)+v*(h==W)+s*(h in special) for h in H]
                   for u,v,s,g in slack],dtype=np.int64)
gap = np.array([g for u,v,s,g in slack])
C2 = lambda x:x*(x-1)//2
C3 = lambda x:x*(x-1)*(x-2)//6
pool = defaultdict(list)
for ht in product(range(3),range(3),range(3),range(3),range(1,4)):
    c = np.array([(*ht,0)[t] for t in typ])
    base = []
    for n,rows in local:
        req = tuple((mask,int(c[i])) for i,mask in rows if c[i])
        cut = max(sum(v for mask,v in req if mask>>j&1) for j in range(n))
        base.append(max(cut,ceil(optimum(n,req))))
    b = raises + base
    a = b.max(axis=1)+gap
    B = b@I
    ok = np.flatnonzero((B<=a[:,None]+(k-1)*c).all(axis=1))
    for j in ok:
        aa,bb,BC = int(a[j]),b[j],B[j]
        V = int(aa**3 - (bb**3).sum() - (3*(aa-BC)*c**2 + 2*(k-1)*c**3).sum())
        Q = int(C3(aa-1)-C3(bb).sum()+((1-aa+BC)*C2(c)-2*(k-1)*C3(c+1)).sum())
        assert V>0 and Q>0
        pool[ht[-1],slack[j][-1]].append((Q,V,aa,(*ht,*slack[j]),tuple(map(int,bb))))
assert sum(map(len,pool.values()))==8374

def obstruction(A,B,z):
    n,rows = intervals[A,B]
    req = tuple((m,z[f]-z[A]) for f,m in rows if z[f]>z[A])
    val = optimum(n,req)
    return (A,B,val,z[B]-z[A]) if val>z[B]-z[A] else None

print("In each nonempty (matched height,gap) stratum, first exactly nef class in (Q,V,a,parameters) order:")
for key,ls in sorted(pool.items()):
    rejected = Counter()
    for Q,V,a,pars,bb in sorted(ls):
        z = {0:0,E:a,**dict.fromkeys(P,0),**dict(zip(H,bb)),
             **{l:(*pars[:5],0)[t] for l,t in zip(L,typ)}}
        if z[T]+sum(z[m] for m in M)>a:
            rejected["disjoint T+four matches"] += 1
            continue
        bad = obstruction(0,E,z)
        if bad:
            rejected["other empty-E"] += 1
            continue
        if any(obstruction(pt,E,z) for pt in P):
            rejected["point-E"] += 1
            continue
        for A,B in intervals:
            assert z[A]<=z[B]
            assert obstruction(A,B,z) is None
        print(key,"minimum Q,V,a =", (Q,V,a),"parameters",pars,
              "lower/earlier tuples excluded",dict(rejected),"intervals certified",len(intervals))
        break
    else:
        print(key,"no nef survivors",dict(rejected))
```
