```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import lcm

import numpy as np
from scipy.optimize import linprog

# Three independent degree-two terminals with all three pairs at distance two:
# either they have a common neighbor or, with three distinct pair witnesses,
# the six vertices form a 6-cycle. Its two alternating triples face opposite
# sides of the cut. Test exactly which exterior laws allow coloring this ring.
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def det4(a,b,c,d):
    return sum((-1)**i*a[i]*det(*(v[:i]+v[i+1:] for v in (b,c,d)))
               for i in range(4))

# Coordinates are the exact masses of masks 3,5,6,7, in eighths.
forms=((-1,1,1,1,2),(3,-1,-1,0,-1),(3,-1,0,-1,-1),(0,1,0,0,0),
       (3,0,-1,-1,-1),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1))
def vertices(extra=()):
    rows=forms+tuple(extra)
    V=set()
    for B in combinations(rows,4):
        cols=list(zip(*(r[1:] for r in B)))
        d=det4(*cols)
        if not d:
            continue
        b=tuple(-r[0] for r in B)
        x=tuple(F(det4(*(cols[:i]+[b]+cols[i+1:])),d) for i in range(4))
        if all(r[0]+dot(r[1:],x)>=0 for r in rows):
            V.add(tuple(r[0]+dot(r[1:],x) for r in forms))
    return sorted(V)

V=vertices()
edges=[]
for a,b in combinations(V,2):
    # The smallest face containing both endpoints has dimension
    # |joint support| minus the rank of the fixed-marginal equations.
    supp=[s for s in range(8) if a[s] or b[s]]
    cc=[(1,*(s>>i&1 for i in range(3))) for s in supp]
    basis=[]
    for col in cc:
        v=list(map(F,col))
        for j,r in basis:
            t=v[j]
            v=[a0-t*b0 for a0,b0 in zip(v,r)]
        if any(v):
            j=next(i for i,t in enumerate(v) if t)
            basis.append((j,[t/v[j] for t in v]))
    if len(supp)-len(basis)==1:
        edges.append((a,b))

up=[k for k in range(1,255) if all(not(k>>s&1) or all(k>>t&1 for t in range(8)
    if s&t==s) for s in range(8))]
def block(k):
    return sum(1<<t for t in range(8) if all(s&t for s in range(8) if k>>s&1))
def mass(h,k):
    return sum(h[s] for s in range(8) if k>>s&1)
def hall(h,g):
    return min(8-mass(h,k)-mass(g,block(k)) for k in up)

# A star cap forces the three terminal palettes to miss three common units.
star=vertices(((-4,1,1,1,2),))
major=sum(1<<s for s in (3,5,6,7))
cuts=[(k,8-max(mass(h,k) for h in star)-max(mass(g,block(k)) for g in star))
      for k in up]
print("two star-capped pieces: failing upward Hall cuts with exact worst slack",
      [(k,str(v)) for k,v in cuts if v<0])
assert [k for k,v in cuts if v<0]==[major]
hists=[]
for x in product(range(4),repeat=4):
    h=tuple(r[0]+dot(r[1:],x) for r in forms)
    if min(h)>=0 and h[0]>=3:
        hists.append(h)
assert all(hall(h,g)>=0 for h,g in product(hists,repeat=2))
print("all ordered integral star-cap law pairs compatible:",len(hists)**2,
      "majority obstruction possible only for fractional profiles with"
      " sum of majority masses >4+4.")

# For balanced output B, each of the three alternate ring vertices U_i has
# palette size 3. W_i sees U_j,U_k (j,k!=i); their union has size 5, so W_i
# must take the entire complement. This fixes W's law exactly.
B=(2,1,1,1,1,1,1,0)
W=[0]*8
for s,k in enumerate(B):
    t=sum(1<<i for i in range(3) if not(s&(7^(1<<i))))
    W[t]+=k
hole2=vertices(((-3,1,1,1,2),))
triple2=vertices(((2,0,0,0,-1),))
print("balanced output; forced opposite internal law",W,
      "min Hall slack against all exterior laws with empty mass >=2",
      min(hall(W,h) for h in hole2),
      "balanced law vs any other side with triple mass <=2",
      min(hall(B,h) for h in triple2))
assert all(hall(W,h)>=0 for h in hole2) and all(hall(B,h)>=0 for h in triple2)

# A ring independent set has size <=2 unless it is one complete alternating
# triple. To reach total marginal mass 6*3 in 8 units therefore requires
# h_left[0]+h_right[0]>=2. Is this also sufficient for arbitrary exterior laws?
# The vertices of (Q x Q) cut by this one halfspace are surviving old vertices
# or intersections with old edges; product edges vary exactly one factor.
points={(a,b) for a,b in product(V,repeat=2) if a[0]+b[0]>=2}
for a,b in edges:
    for c in V:
        lo,hi=a[0]+c[0],b[0]+c[0]
        if min(lo,hi)<2<max(lo,hi):
            f=(2-lo)/(hi-lo)
            q=tuple(u+(v-u)*f for u,v in zip(a,b))
            points.update(((q,c),(c,q)))
print("unrestricted exterior polytope vertices/edges",len(V),len(edges),
      "candidate product vertices after necessary cut",len(points),flush=True)

def icon(xs):
    fs=[F(float(v)).limit_denominator(10**7) for v in xs]
    d=lcm(*(q.denominator for q in fs))
   return d,np.array([q.numerator*(d//q.denominator) for q in fs],dtype=object)

def ring(a,b):
    S=[s for s in range(8) if a[s]]
    T=[t for t in range(8) if b[t]]
    cols=[]
    for s,t in product(S,T):
        valid=[u|(v<<3) for u,v in product(range(8),repeat=2)
               if not(u&s or v&t)
               and all(not(v>>i&1 and u&(7^(1<<i))) for i in range(3))]
        for r in valid:
            if all((r|(1<<i)) not in valid for i in range(6) if not r>>i&1):
                cols.append((s,t,r))
    eq=np.array([[int(s==m) for s,t,r in cols] for m in S]
                +[[int(t==m) for s,t,r in cols] for m in T],dtype=int)
    ub=np.array([[-(r>>i&1) for s,t,r in cols] for i in range(6)],dtype=int)
    rhs=[a[m] for m in S]+[b[m] for m in T]
    sol=linprog(np.zeros(len(cols)),A_eq=eq,b_eq=list(map(float,rhs)),
                A_ub=ub,b_ub=[-3]*6,method="highs-ds")
    if sol.success:
        js=np.flatnonzero(sol.x>0)
        d,w=icon(sol.x[js])
        assert min(w)>=0 and list(eq[:,js]@w)==[x*d for x in rhs]
        assert max(ub[:,js]@w)<=-3*d
        return True,None
    assert sol.status==2
    M=np.vstack((eq,ub))
    rr=rhs+[-3]*6
    dual=linprog(np.zeros(len(rr)),A_ub=np.vstack((-M.T,list(map(float,rr)))),
                 b_ub=np.r_[np.zeros(len(cols)),-1],bounds=[(None,None)]*len(rhs)
                 +[(0,None)]*6,method="highs-ds")
    assert dual.success
    _,y=icon(dual.x)
    assert min(y[len(rhs):])>=0 and min(y@M)>=0 and dot(rr,y)<0
    return False,(S,T,list(y),dot(rr,y))

from itertools import permutations
perms=list(permutations(range(3)))
@lru_cache(None)
def images(h):
    return [tuple(h[sum(((s>>i)&1)<<p[i] for i in range(3))] for s in range(8))
            for p in perms]
def orbit(a,b):
    return {(x,y) for x,y in zip(images(a),images(b))}|{
            (y,x) for x,y in zip(images(a),images(b))}
stats=Counter()
bad=[]
while points:
    a,b=min(points)
    o=orbit(a,b)
    assert o<=points
    points-=o
    ok,cert=ring(a,b)
    stats["certified feasible" if ok else "certified incompatible exterior laws"]+=len(o)
    if not ok:
        bad.append((a,b,cert))
print("alternating 6-cycle exterior-law test",dict(stats))
if bad:
    print("first exact boundary obstruction (not a graph counterexample)",bad[0])
else:
    print("At all orders the alternating 6-cycle extends exactly when the two"
          " exterior empty masses sum to at least 2, in eighths. Mix the"
          " certificates at vertices of the sliced product polytope.")
```
