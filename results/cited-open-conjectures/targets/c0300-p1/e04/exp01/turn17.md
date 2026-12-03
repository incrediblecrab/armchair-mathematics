```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm
from time import monotonic

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = monotonic()

def sets(n, edges):
    return [s for s in range(1 << n)
            if all(not ((s >> u) & (s >> v) & 1) for u, v in edges)]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def rational(xs):
    return [F(float(x)).limit_denominator(10**7) for x in xs]

# Adjacent-side holdout: a pentagon whose three consecutive terminals meet
# b,a,c in that order. On the other side suppose a and b have a common
# neighbor x. The two pentagons share one edge. Remove their union:
# the exposed positions, in cyclic order, are c, the other neighbor of a,
# the remaining neighbor of x (if present), and the other neighbor of b.
patch = [(0,1),(1,3),(3,4),(4,2),(2,0),(0,5),(5,7),(7,6),(6,1)]
feet = (2,5,7,6)
assert len(patch) == 9
outcomes = {}
allI = sets(8, patch)
for s in range(16):
    fit = {I for I in allI if all(not (s >> j & 1 and I >> t & 1)
                                  for j,t in enumerate(feet))}
    outcomes[s] = [I for I in sorted(fit)
                   if all((I | 1 << v) not in fit for v in range(8) if not I >> v & 1)]

# Search for a *single fractional rule*, or a fixed mixture of such rules,
# for replacing the two pentagons by smaller disk graphs. A rule is allowed
# to see both the four exterior bits and the sampled cap independent set.
# For each patch vertex its guarantee for every fractional coloring of the
# cap is certified by an LP dual. This is stronger than testing a selection
# of precolorings. For now the four exterior vertices are distinct: cap feet
# are distinct as well, so exterior edges cannot create a triangle.
def menu():
    yield ("empty",0,(),(-1,)*4)
    for n in range(4,8):
        cycle = tuple((j,(j+1)%n) for j in range(n))
        for p in combinations(range(n),4):
            for shift in range(4):
                q = p[shift:]+p[:shift]
                yield (f"C{n}:{q}",n,cycle,q)
        if n >= 6:
            for a,b in combinations(range(n),2):
                if min(b-a,n-b+a)<3:
                    continue
                for p in combinations([i for i in range(n) if i not in (a,b)],4):
                    for shift in range(4):
                        q = p[shift:]+p[:shift]
                        yield (f"C{n}+{a}{b}:{q}",n,cycle+((a,b),),q)
    # Delete one degree-two vertex or shorten an ear in the original patch.
    for rem in (3,4):
        order = sorted(set(range(8))-{rem})
        edges = tuple((order.index(u),order.index(v)) for u,v in patch if rem not in (u,v))
        q = tuple(order.index(v) for v in feet)
        yield (f"delete{rem}",7,edges,q)
    edges = [(0,1),(1,3),(3,2),(2,0),(0,4),(4,6),(6,5),(5,1)]
    yield ("square+pentagon",7,tuple(edges),(2,4,6,5))

def signature(g):
    _,n,ed,p = g
    # Canonicalize only by internal relabelings keeping the ordered feet.
    used = list(v for v in p if v>=0)
    free = sorted(set(range(n))-set(used))
    best = None
    for extra in permutations(free):
        order = used+list(extra)
        key = tuple(sorted(tuple(sorted((order.index(u),order.index(v)))) for u,v in ed))
        if best is None or key<best:
            best=key
    return n,p.count(-1),best

caps = []
seen = set()
for g in menu():
    key=signature(g)
    if key not in seen:
        seen.add(key)
        caps.append(g)
caps.sort(key=lambda g:(g[0] not in ("square+pentagon","delete3","delete4"),
                        g[1],g[0]))
print("candidate smaller four-port caps",len(caps),flush=True)

def states(g):
    _,n,ed,p = g
    Is=sets(n,ed)
    for s in range(16):
        blocked=sum(1<<v for j,v in enumerate(p) if v>=0 and s>>j&1)
        fit={I for I in Is if not I&blocked}
        for I in sorted(fit):
            if all(I|(1<<v) not in fit for v in range(n) if not I>>v&1):
                yield s,I

# A robust rule need not give all vertices their demand. Keep its exact
# vertex guarantees, and mix rules over different smaller completions.
# A separation oracle chooses the next rule for nonnegative patch weights.
def builder(g):
    _,n,ed,p=g
    st=list(states(g))
    ne=len(st)
    nr=ne+8*ne
    rows,cols,data=[],[],[]
    bounds=[]
    def cell(i,j,k):
        if k:
            rows.append(i);cols.append(j);data.append(k)
    for j,(s,I) in enumerate(st):
        for P in outcomes[s]:
            v=len(bounds)
            bounds.append((0,None))
            cell(j,v,1)
            for i in range(8):
                if P>>i&1:
                    cell(ne+8*j+i,v,-1)
    first=len(bounds)
    # Exterior vertices have exact marginal 3; cap interior vertices have
    # marginal >=3 since we may extend to maximality for each exterior mask.
    features=[[1]+[(s>>k)&1 for k in range(4)]+[(I>>k)&1 for k in range(n)]
              for s,I in st]
    for i in range(8):
        for k in range(5+n):
            v=len(bounds)
            bounds.append((None,None) if k<5 else (0,None))
            for j,f in enumerate(features):
                cell(ne+8*j+i,v,f[k])
    A=coo_matrix((data,(rows,cols)),shape=(nr,len(bounds))).tocsr()
    return A[:ne],A[ne:],bounds,first,np.array([8]+[3]*(4+n)),features,st

cache={}
def rule(g,wt):
    if g[0] not in cache:
        cache[g[0]]=builder(g)
    E,B,bounds,f,rhs,features,st=cache[g[0]]
    objective=np.r_[np.zeros(f),-np.outer(np.array(wt,dtype=float),rhs).ravel()]
    res=linprog(objective,A_eq=E,b_eq=np.ones(E.shape[0]),A_ub=B,
                b_ub=np.zeros(B.shape[0]),bounds=bounds,method="highs-ds")
    assert res.success,(g[0],res.message)
    ds=res.x[f:].reshape(8,-1)@rhs
    return ds,res.x

def certify(g,x):
    E,B,bounds,f,rhs,features,st=cache[g[0]]
    z=rational(x)
    den=lcm(*(v.denominator for v in z))
    v=[int(q*den) for q in z]
    assert all(lo is None or k>=0 for (lo,hi),k in zip(bounds,v))
    def evalrow(A,i):
        beg,end=A.indptr[i:i+2]
        return sum(int(a)*v[j] for a,j in zip(A.data[beg:end],A.indices[beg:end]))
    assert all(evalrow(E,i)==den for i in range(E.shape[0]))
    assert all(evalrow(B,i)<=0 for i in range(B.shape[0]))
    return tuple(dot(rhs.tolist(),w) for w in
                 [z[f+j*len(rhs):f+(j+1)*len(rhs)] for j in range(8)])

# Try the handful of natural caps first, then the rest until time expires.
records=[]
exist=set()
def save(g,D,x):
    key=tuple(round(float(v),8) for v in D)
    if key not in exist:
        exist.add(key)
        records.append((g,D,x))

def master():
    T=np.array([r[1] for r in records]).T
    lp=linprog([0]*T.shape[1]+[-1],A_ub=np.c_[-T,np.ones(8)],b_ub=np.zeros(8),
               A_eq=[[1]*T.shape[1]+[0]],b_eq=[1],method="highs-ds")
    assert lp.success
    return lp.x[-1],lp.x[:-1],-lp.ineqlin.marginals

def check_mix(w):
    take=np.flatnonzero(w>1e-10)
    q=rational(w[take])
    if sum(q)!=1 or min(q)<0:
        return None
    details=[]
    for j,t in zip(take,q):
        g,_,x=records[j]
        details.append((t,g[0],certify(g,x)))
    cover=tuple(sum(t*d[k] for t,g,d in details) for k in range(8))
    if min(cover)>=3:
        return details,cover
    return None

D,x=rule(caps[0],[1]*8)
save(caps[0],D,x)
cert=None
for poolsize in (4,8,16,len(caps)):
    for it in range(45):
        if monotonic()-start>220:
            break
        val,q,w=master()
        if val>=3-1e-9:
            cert=check_mix(q)
            if cert:
                break
        best=float("-inf")
        for g in caps[:poolsize]:
            if monotonic()-start>225:
                break
            D,x=rule(g,w)
            obj=dot(w,D)
            best=max(best,obj)
            if obj>val+1e-7:
                save(g,D,x)
                if obj>3+1e-6:
                    break
        if best<=val+1e-7:
            break
    if cert or monotonic()-start>220:
        break
print("two-pentagon scan: distinct rules",len(records),
      "exact universal mixture" if cert else "no certified rule mixture",
      cert if cert else None,flush=True)

# Handle the all-distance-two, distinct-witness topology separately: C5 plus
# the alternating 6-cycle on the right. C5 can make exactly one unit of
# empty-terminal mass; an exterior disk completion can supply the other unit.
# Verify the sharp pentagon value directly from its definition.
C5=[(i,(i+1)%5) for i in range(5)]
Is=sets(5,C5)
eq=np.array([[1]*len(Is)]+[[(I>>v)&1 for I in Is] for v in range(5)])
rhs=[8]+[3]*5
obj=[-int((I&7)==0) for I in Is]
sol=linprog(obj,A_eq=eq,b_eq=rhs,method="highs-ds")
assert sol.success
z=rational(sol.x); y=rational(sol.eqlin.marginals)
assert min(z)>=0 and [dot(r,z) for r in eq.tolist()]==rhs
assert all(dot(y,r)<=k for r,k in zip(eq.T.tolist(),obj))
assert dot(y,rhs)==dot(obj,z)==-1
print("C5 consecutive terminals maximum empty mass 1 in eighths; primal",
      [(i,str(a)) for i,a in zip(Is,z) if a],flush=True)

# At least two of the three remaining ring neighbors are nonadjacent. Cap
# that pair by a common neighbor d; connect d by a length-three path to the
# third exterior vertex. The cap excludes d from the first two palettes and
# bounds its intersection with the third by 2, hence leaves >=1 empty unit.
G=[(0,3),(1,3),(3,4),(4,5),(5,2)]
cols=sets(6,G)
eq=[[1]*len(cols)]+[[(I>>v)&1 for I in cols] for v in range(6)]
rhs=[8]+[3]*6
obj=[int((I&7)==0) for I in cols]
sol=linprog(obj,A_eq=eq,b_eq=rhs,method="highs-ds")
assert sol.success
z=rational(sol.x); y=rational(sol.eqlin.marginals)
assert min(z)>=0 and [dot(r,z) for r in eq]==rhs
assert all(dot(y,r)<=k for r,k in zip(zip(*eq),obj))
assert dot(y,rhs)==dot(obj,z)==1
print("three-new-vertex exterior cap, sharp minimum empty mass",dot(obj,z),
      "exact dual",list(map(str,y)),"so the two empty masses reach the sharp"
      " 6-cycle extension threshold 2. For coincident or absent exterior"
      " neighbors there are at most two actual palettes and their complement"
      " already has mass >=2; a missing attachment imposes no prohibition.",
      "elapsed",round(monotonic()-start,1))
```
