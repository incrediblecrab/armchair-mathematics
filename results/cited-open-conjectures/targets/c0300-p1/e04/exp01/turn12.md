```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm

import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Can a vertex-minimal counterexample have independent terminals on BOTH
# sides? First seek a law with empty mass >=3 and majority mass <=4, in
# eighths. Unlike the earlier sufficient region, this allows triple masks.
forms = ((-1,1,1,1,2), (3,-1,-1,0,-1), (3,-1,0,-1,-1), (0,1,0,0,0),
         (3,0,-1,-1,-1), (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1))
major = [s for s in range(8) if s.bit_count() >= 2]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def verts(*extra):
    rows = forms + extra
    V = set()
    for active in combinations(rows,4):
        M = sp.Matrix([r[1:] for r in active])
        if M.det() == 0:
            continue
        x = tuple(map(F,M.inv()*sp.Matrix([-r[0] for r in active])))
        if all(r[0]+dot(r[1:],x)>=0 for r in rows):
            h = tuple(r[0]+dot(r[1:],x) for r in forms)
            assert sum(h)==8 and all(sum(h[s] for s in range(8) if s>>i&1)==3
                                    for i in range(3))
            assert h[0] == -1 + sum(h[s] for s in major) + h[7]
            V.add(h)
    assert V
    return sorted(V)

V = verts()
star = verts((-4,1,1,1,2))
safe = verts((-4,1,1,1,2),(4,-1,-1,-1,-1))
def hall(L,R):
    slacks = []
    for cut in range(256):
        S = [s for s in range(8) if cut>>s&1]
        T = [t for t in range(8) if all(t&s for s in S)]
        slacks.append(8-max(sum(h[s] for s in S) for h in L)
                       -max(sum(g[t] for t in T) for g in R))
    return slacks
slack = hall(safe,safe)
assert min(slack)>=0
print("low-majority star region: vertices",len(safe),"Hall cuts",len(slack),
      "exact minimum slack",min(slack))

# If two independent terminals in a piece have distance >2, add their
# edge. This planar completion enforces M<=3, since all doubletons must
# contain the third terminal and the triple is impossible. A different
# completion adds a common neighbor (no triangles), enforcing h0>=3.
# Both completions are smaller than the join. When the star law has M>4,
# interpolate to M=4, where h0=M-1+h7>=3 irrespective of the edge law.
edge = verts((0,-1,0,0,-1))
mmax = max(sum(h[s] for s in major) for h in edge)
assert mmax == 3
weights = set()
for h in star:
    a = sum(h[s] for s in major)
    for g in edge:
        b = sum(g[s] for s in major)
        t = F(0) if a<=4 else (a-4)/(a-b)
        z = tuple((1-t)*x+t*y for x,y in zip(h,g))
        assert 0<=t<=1 and z[0]>=3 and sum(z[s] for s in major)<=4
        weights.add(t)
print("star/edge adaptive interpolation: exact edge M maximum",mmax,
      "edge weights needed on vertex pairs",list(map(str,sorted(weights))))

# Remaining topology 1: the terminals all see a common vertex c. Delete
# c and the three terminals. Let e be the law of the terminals' three
# OTHER neighbors, allowing repetitions. Is it always possible to color
# the deleted vertices with a low-majority star law?
def rat(x):
    return [F(float(t)).limit_denominator(10**7) for t in x]

def common_neighbor(e):
    S = [s for s in range(8) if e[s]]
    cols = [(s,t) for s in S for t in range(8) if not s&t]
    A = [[int(s==k) for s,t in cols] for k in S]
    A += [[(t>>i)&1 for s,t in cols] for i in range(3)]
    rhs = [e[s] for s in S]+[3]*3
    r = [-int(t==0) for s,t in cols]
    c = [int(t in major) for s,t in cols]
    sol = linprog(c,A_eq=A,b_eq=list(map(float,rhs)),A_ub=[r],b_ub=[-3],method="highs-ds")
    assert sol.success,sol.message
    x = rat(sol.x)
    y = rat(sol.eqlin.marginals)
    d, = rat(sol.ineqlin.marginals)
    assert min(x)>=0 and [dot(row,x) for row in A]==rhs and dot(r,x)<=-3
    assert d<=0 and all(dot(y,col)+d*rj<=cj for col,rj,cj in zip(zip(*A),r,c))
    opt = dot(x,c)
    assert opt==dot(y,rhs)-3*d
    h = tuple(sum(z for (s,m),z in zip(cols,x) if t==m) for t in range(8))
    return opt,h,[(s,t,str(z)) for (s,t),z in zip(cols,x) if z]

common = [(e,*common_neighbor(e)) for e in V]
worst = max(r[1] for r in common)
print("common-neighbor repair: exact minimum majority histogram at exterior vertices",
      dict(Counter(str(row[1]) for row in common)))
print("worst",str(worst),"example (exterior, minimum, terminal law, coupling)",
      next(row for row in common if row[1]==worst))
if worst<=4:
    print("Every common-neighbor piece gets a low-majority star law by convexity."
          " Put c on any three units of the empty-terminal mask.")

# Remaining topology 2: all pairs have distance two but no vertex sees all
# three. Their pair witnesses are distinct, and the terminals have degree
# two, so they and their witnesses induce the alternating 6-cycle. On the
# opposite piece the terminals are independent/cofacial: add a star center,
# then remove it from its coloring, giving exterior empty mass >=3.
# Recheck the ring extension for precisely this subclass, including arbitrary
# distributions on the other three neighbors (possibly repeated or missing).
ring_masks = [u|(v<<3) for u in range(8) for v in range(8)
              if all(not(v>>i&1 and u&(7^(1<<i))) for i in range(3))]
def ring(e,g):
    S = [s for s in range(8) if e[s]]
    T = [t for t in range(8) if g[t]]
    cols = []
    for s in S:
        for t in T:
            fit = {r for r in ring_masks if not(r & (s|(t<<3)))}
            for r in fit:
                if all((r|(1<<i)) not in fit for i in range(6) if not(r>>i&1)):
                    cols.append((s,t,r))
    A = [[int(s==k) for s,t,r in cols] for k in S]
    A += [[int(t==k) for s,t,r in cols] for k in T]
    B = [[-((r>>i)&1) for s,t,r in cols] for i in range(6)]
    rhs = [e[s] for s in S]+[g[t] for t in T]
    sol = linprog(np.zeros(len(cols)),A_eq=A,b_eq=list(map(float,rhs)),
                  A_ub=B,b_ub=[-3]*6,method="highs-ds")
    assert sol.success,sol.message
    js = np.flatnonzero(sol.x>0)
    x = rat(sol.x[js])
    den = lcm(*(q.denominator for q in x))
    w = np.array([int(den*q) for q in x],dtype=object)
    assert min(w)>=0 and list(np.array(A)[:,js]@w)==[den*q for q in rhs]
    assert max(np.array(B)[:,js]@w)<=-3*den
    return den

ds = Counter(ring(e,g) for e in star for g in V)
print("one star-capped exterior against arbitrary exterior across ring:",
      sum(ds.values()),"exact vertex-pair certificates, denominators",dict(sorted(ds.items())))
if worst<=4:
    print("ALL ORDERS, independent terminals on both sides: no vertex-minimal"
          " counterexample to the planar 8/3 conjecture can have such a three-edge"
          " cut. A ring side reduces immediately using the opposite star cap;"
          " otherwise each side admits a low-majority star law by the distance"
          " or common-neighbor case, and the two laws couple. This is a minimal"
          " counterexample reduction, not a proof from individual colorability alone.")
```
