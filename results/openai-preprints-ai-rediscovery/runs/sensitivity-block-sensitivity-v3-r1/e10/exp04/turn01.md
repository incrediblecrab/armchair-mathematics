```python
from fractions import Fraction as F
from collections import Counter
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Seven arbitrary vertex-disjoint odd cycles of minimal sensitive pairs.
# A shape is an ordered uniform injection of its component slots into the seven
# cycle labels. Independently in each slot choose a uniform vertex (S) or a
# uniform edge (E). Permuting slots does not change the law after permuting types.
# Write p,q,u,v for the mean colors of SS, ES, SSS, ESS, with base color zero.
#
# Unused cycle addition: give each of the L singleton choices weight 3/L <= 1.
# Its total weight is exactly 3, independent of the label. Thus after normalizing,
# the new label is uniform among unused labels; conditional on it the vertex is
# uniform. Forgetting the new slot recovers the original marginal exactly.
# Completion in an S slot: each vertex has two incident edges, and each edge has
# two endpoints, so choosing either completion uniformly gives a uniform edge.
# Deletion in an E slot: each edge has two endpoints and each vertex occurs twice,
# so retaining either endpoint uniformly gives a uniform vertex. Neither operation
# reweights labels or other slots. All counted flips at a fixed input are distinct.
#
# In a batch of total weight d with source/target mean colors x,y, the expected
# false-to-true count is >= d*(y-x); the true-to-false count is >= d*(x-y).
# At a common source the respective budgets are 4*(1-x) and 4*x.
# S is false and has two known true completions; E is true and has two known
# false deletions. Their six unused labels yield 18p<=2 and 18(1-q)<=2.
# SS: four completions to ES and 15 additions to SSS, false-source budget.
# ES: two deletions to SS and 15 additions to ESS, true-source budget.
# SSS: six completions to ESS, false-source budget.
# Rows are coefficients of (p,q,u,v) followed by the RHS.
rows = [(18,0,0,0,2), (0,-18,0,0,-16), (-15,4,15,0,4),
        (-2,13,0,-15,0), (0,0,-2,6,4)]
mult = [F(42,18), F(86,18), 2, 6, 15]
combined = tuple(sum(w*r[j] for w,r in zip(mult,rows)) for j in range(5))
assert combined[:4] == (0,0,0,0) and combined[4] < 0
print("Seven-cycle certificate: 0 <=", combined[4])

# Half-integral support consists of a singletons, e independent edges and t odd
# cycles. Rounding each cycle L down to (L-1)/2 edges gives b<=15. With t<=6
# and b+t/2>16 we have 14<=b<=15. Keep 33-2b of the cycles fractional and
# round the rest: mass exactly 33/2, t'=3 or 5, and 33-a coordinates.
profiles = []
for t in (3,5):
    for a in range(5):
        for L in combinations_with_replacement(range(3,34,2),t):
            rem = 33-2*a-sum(L)
            if rem >= 0 and rem%2 == 0:
                profiles.append((a,rem//2,L))
print("Residual profile counts by (cycles,singletons):",
      sorted(Counter((len(L),a) for a,e,L in profiles).items()))

# First profile: five triangles and nine disjoint edges. The unknown Boolean
# function is NOT assumed invariant. Average its color over each orbit; every
# directed orbit incidence has uniform endpoint marginals since the action is
# transitive on each endpoint orbit and the incidence is invariant.
# y_ij lower bounds the necessary false-to-true flow per i->j incidence.
def first_profile(radius):
    # Histograms omit bin zero: (triangles of occupancy 1,2,3; edges of 1,2).
    states = [(a,b,c,d,e) for a in range(6) for b in range(6-a)
              for c in range(6-a-b) for d in range(10) for e in range(10-d)
              if a+2*b+3*c+d+2*e <= radius]
    idx = {s:i for i,s in enumerate(states)}
    n = len(states)
    arcs = {}
    for i,s in enumerate(states):
        for off,k,m in [(0,3,5),(3,2,9)]:
            h = [m-sum(s[off:off+k]), *s[off:off+k]]
            for j in range(k):
                if not h[j]:
                    continue
                z = list(s)
                if j:
                    z[off+j-1] -= 1
                z[off+j] += 1
                z = tuple(z)
                if z not in idx:
                    continue
                l = idx[z]
                arcs[i,l] = h[j]*(k-j)
                arcs[l,i] = (h[j+1]+1)*(j+1)
    # First 2n rows: false and true budgets at each orbit. Remaining rows:
    # p_j-p_i-y_ij<=0. Minimize a common additive budget slack.
    M = n+len(arcs)
    R,C,V = [],[],[]
    rhs = [4]*n+[0]*(n+len(arcs))
    def add(r,c,v):
        R.append(r); C.append(c); V.append(v)
    for i in range(n):
        add(i,i,4); add(n+i,i,-4)
        add(i,M,-1); add(n+i,M,-1)
    for k,((i,j),deg) in enumerate(arcs.items()):
        col = n+k
        add(i,col,deg); add(n+j,col,arcs[j,i])
        r = 2*n+k
        add(r,j,1); add(r,i,-1); add(r,col,-1)
    A = coo_matrix((np.array(V,dtype=np.int64),(R,C)),
                   shape=(len(rhs),M+1)).tocsr()
    bounds = [(0,1)]*M + [(0,None)]
    for s,color in [((0,0,0,0,0),0),((1,0,0,0,0),0),((0,0,0,1,0),0),
                    ((0,1,0,0,0),1),((0,0,0,0,1),1)]:
        bounds[idx[s]] = (color,color)
    cost = np.zeros(M+1); cost[M] = 1
    sol = linprog(cost,A_ub=A,b_ub=rhs,bounds=bounds,method="highs",
                  options={"time_limit":25})
    print("radius",radius,"orbits",n,"directed incidences",len(arcs),
          "slack",sol.fun,"status",sol.status,flush=True)
    if sol.status != 0 or sol.fun < 1e-8:
        return False
    # Certify infeasibility of ZERO slack using integers only. For lambda>=0,
    # any solution in the box must have min_box(lambda A x) <= lambda b.
    for scale in (10**5,10**8,10**11):
        lam = np.maximum(0,np.rint(-scale*sol.ineqlin.marginals)).astype(np.int64)
        coeff = A[:,:M].T @ lam
        lhs = sum(int(c)*(lo if c>=0 else hi)
                  for c,(lo,hi) in zip(coeff,bounds[:M]))
        right = sum(int(w)*int(b) for w,b in zip(lam,rhs))
        if lhs > right:
            nz = np.flatnonzero(lam)
            print("Exact box certificate:",lhs,">",right,"scale",scale,
                  "nonzero rows",len(nz))
            if len(nz)<=100:
                print([(int(i),int(lam[i])) for i in nz])
            return True
    print("Numerical separation only: rational certification failed")
    return False

for radius in (3,4,5,6,8,10,12):
    if first_profile(radius):
        break
```
