```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm

import numpy as np
from scipy.optimize import linprog

# Mixed case: ONLY the left piece has an adjacent terminal pair u,v.
# Their remaining neighbors are x,y; the third terminal is z. Try replacing
# the whole left side by a small tree on the right, with arm lengths L[i]
# to right terminal i. The right terminals here are independent.
# Crucially the tree may depend on the exterior-law vertex: convex mixing
# keeps the left exterior's original distribution and the right marginals.
forms = ((-1,1,1,1,2),(3,-1,-1,0,-1),(3,-1,0,-1,-1),
         (0,1,0,0,0),(3,0,-1,-1,-1),(0,0,1,0,0),
         (0,0,0,1,0),(0,0,0,0,1))
def hist(x):
    return tuple(c+sum(u*v for u,v in zip(row,x)) for c,*row in forms)
def normalize(row):
    d = gcd(*map(abs,row))
    return tuple(i//d for i in row) if d else tuple(row)
# Represent a necessary constraint as c + row.x >= 0.
base = list(forms)
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))
def det4(a,b,c,d):
    return sum((-1)**i*a[i]*det3(*(r[:i]+r[i+1:] for r in (b,c,d))) for i in range(4))
def vertices(constraints):
    out=set()
    for rows in combinations(constraints,4):
        cols=list(zip(*(r[1:] for r in rows)))
        d=det4(*cols)
        if not d:
            continue
        rhs=tuple(-r[0] for r in rows)
        nums=[det4(*(cols[:i]+[rhs]+cols[i+1:])) for i in range(4)]
        if d<0:
            nums=[-v for v in nums]
            d=-d
        if all(r[0]*d+sum(v*w for v,w in zip(r[1:],nums))>=0 for r in constraints):
            h=hist([F(v,d) for v in nums])
            assert min(h)>=0 and sum(h)==8
            out.add(h)
    assert out
    return sorted(out)

exteriors=vertices(base+[(2,-1,0,0,-1)]) # |X intersect Y| <= 2
assert len(exteriors)==15

def cap_outer(legs):
    # For arms of length 1 the center avoids the corresponding right terminal.
    # For length 2 its overlap is >=1; for length 3 it is <=2. Length 4
    # here denotes an absent arm (no constraint at this terminal).
    idx=[i for i in range(3) if legs[i] in (2,3)]
    derived=set()
    for lam in product(range(-3,4),repeat=1+len(idx)):
        if any((v<0 if legs[i]==2 else v>0) for i,v in zip(idx,lam[1:])):
            continue
        need=3*lam[0]+sum(v*(1 if legs[i]==2 else 2) for i,v in zip(idx,lam[1:]))
        w=[max(0,lam[0]+sum(v*((m>>i)&1) for i,v in zip(idx,lam[1:])))
           if not any((m>>i&1) and legs[i]==1 for i in range(3)) else 0
           for m in range(8)]
        r=[sum(wi*fm[j] for wi,fm in zip(w,forms)) for j in range(5)]
        r[0]-=need
        if not any(r[1:]):
            assert r[0]>=0
        else:
            derived.add(normalize(r))
    # Dropping any inequalities only makes this a more conservative test.
    keep=list(base)
    for r in sorted(derived,key=lambda r:(sum(abs(v) for v in r[1:]),r)):
        A=np.array(keep)
        sol=linprog(r[1:],A_ub=-A[:,1:],b_ub=A[:,0],bounds=(None,None),method="highs-ds")
        assert sol.success
        if sol.fun+r[0]<-1e-8:
            keep.append(r)
    return keep,vertices(keep)

def rationals(x):
    vals=[F(float(v)).limit_denominator(10**7) for v in x]
    d=lcm(*(q.denominator for q in vals))
    return d,np.array([q.numerator*(d//q.denominator) for q in vals],dtype=object)

@lru_cache(None)
def extension(e,h):
    S=[s for s in range(8) if e[s]]
    T=[t for t in range(8) if h[t]]
    # k records which of u,v is selected (never both).
    cols=[(s,t,k) for s,t,k in product(S,T,(0,1,2))
          if not (s&t&4) and not (k&(s|t))]
    A=np.array([[int(s==m) for s,t,k in cols] for m in S]
               +[[int(t==m) for s,t,k in cols] for m in T]
               +[[int(k==j) for s,t,k in cols] for j in (1,2)],dtype=int)
    rhs=[e[s] for s in S]+[h[t] for t in T]+[3,3]
    b=np.array(list(map(float,rhs)))
    if cols:
        sol=linprog(np.zeros(len(cols)),A_eq=A,b_eq=b,method="highs-ds")
        if sol.success:
            d,w=rationals(sol.x)
            assert min(w)>=0 and list(A@w)==[d*q for q in rhs]
            return True
        assert sol.status==2
    dual=linprog(np.zeros(len(b)),A_ub=np.vstack((-A.T,b)),
                 b_ub=np.r_[np.zeros(len(cols)),-1],bounds=(None,None),method="highs-ds")
    assert dual.success
    _,y=rationals(dual.x)
    assert all(v>=0 for v in y@A) and sum(v*q for v,q in zip(y,rhs))<0
    return False

choices=[(1,2,4),(1,2,1),(2,1,1),(1,2,2),(2,1,2),(1,2,3),(2,1,3)]
passed={e:[] for e in exteriors}
for legs in choices:
    rows,Q=cap_outer(legs)
    successful=0
    for e in exteriors:
        if all(extension(e,h) for h in Q):
            successful+=1
            passed[e].append(legs)
    print("tree arms",legs,"outer halfspaces/vertices",len(rows),len(Q),
          "exterior types certified",successful,flush=True)

for i,e in enumerate(exteriors):
    print("exterior",i,tuple(map(str,e)),"usable trees",passed[e])
print("exact joint feasibility/infeasibility checks",extension.cache_info().currsize)
if all(passed.values()):
    sizes=[min(1+sum(v-1 for v in legs if v!=4) for legs in passed[e]) for e in exteriors]
    print("ALL MIXED EXTERIOR TYPES COVERED; maximum required replacement order",max(sizes))
    print("Hence a vertex-minimal counterexample with an adjacent pair on one side"
          " and independent terminals on the other cannot have the adjacent-pair"
          " side larger than this replacement bound. This uses colorability of"
          " smaller planar completions, not just colorability of the two pieces.")
else:
    print("These sufficient replacements leave",sum(not v for v in passed.values()),
          "exterior types unresolved; an obstructed fixed law is not a graph counterexample.")
```
