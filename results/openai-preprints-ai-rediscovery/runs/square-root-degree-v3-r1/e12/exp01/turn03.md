```python
from itertools import product, combinations_with_replacement
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Width five, positive-bias branch. A minimal hit has weights (3,2,1)
# and becomes a non-hit on removing any row. Fractional product-measure
# capacities hold after conditioning on either value of any coordinate.
d = 5
bias = [(j,12-j) for j in range(1,12)]
mass = [[u**(5-r)*v**r for r in range(3)] for u,v in bias]
def layer(n,q):
    def C(a,b):
        return comb(a,b) if 0<=b<=a else 0
    return all(sum(q[r]*C(n-5,k-r) for r in range(3))<=C(n,k)
               for k in range(n+1))

def types(q):
    ans = []
    for A in product(*(range(x+1) for x in q)):
        for B in product(*(range(q[r]-A[r]+1) if r else range(1) for r in range(3))):
            a,b = sum(A),sum(B)
            if not (a or b):
                continue
            # All one-minus rows have different minus coordinates.
            if B[1]>1:
                continue
            for (u,v),w in zip(bias,mass):
                # If this bit is plus: rows with it free retain mass,
                # those with fixed plus multiply mass by (u+v)/u.
                F=sum((q[r]-A[r]-B[r])*w[r] for r in range(3))
                if (u*F+12*sum(A[r]*w[r] for r in range(3)) > u*12**5 or
                    v*F+12*sum(B[r]*w[r] for r in range(3)) > v*12**5):
                    break
            else:
                ans.append((A,B))
    return ans

for q in product(range(2),range(10),range(27)):
    v=sum(q[r]*(3-r) for r in range(3))
    if v<26 or any(q[r] and v-(3-r)>=26 for r in range(3)):
        continue
    if q[0] and q[1]>5:
        continue
    if any(sum(a*b for a,b in zip(q,w))>12**5 for w in mass):
        continue
    # Color the graph on coordinates that puts an edge between every pair
    # of opposite literals WITHIN a row. A k-critical subgraph has at
    # least k(k-1)/2 edges. Merge equal colors then pad duplicate signs
    # with unused coordinates, preserving every between-row conflict.
    edges = sum(q[r]*r*(5-r) for r in range(3))
    N=5
    while (N+1)*N//2<=edges:
        N+=1
    if not layer(N,q):
        print(q,"excluded by compression to",N,flush=True)
        continue
    ts=types(q)
    # Count (fixed signs,type) and pairwise conflicts of each type pair
    # in the compressed packing. Include the count of all columns (=N,
    # allowing unused columns), and conditional layer counts at arity N.
    def C(n,k):
        return comb(n,k) if 0<=k<=n else 0
    def conditional(A,B):
        F=[q[r]-A[r]-B[r] for r in range(3)]
        for k in range(N):
            free=sum(F[r]*C(N-6,k-r) for r in range(3))
            if free+sum(A[r]*C(N-5,k-r) for r in range(3))>C(N-1,k):
                return False
            if free+sum(B[r]*C(N-5,k-r+1) for r in range(3))>C(N-1,k):
                return False
        return True
    ts=[(A,B) for A,B in ts if conditional(A,B)]+[((0,0,0),(0,0,0))]
    eq=np.array([[1,*A,*B] for A,B in ts],dtype=int).T
    rhs=[N,*((d-r)*q[r] for r in range(3)),*(r*q[r] for r in range(3))]
    pairs=list(combinations_with_replacement(range(3),2))
    def cover(A,B,r,s):
        return A[r]*B[s]+(A[s]*B[r] if s!=r else 0)
    ub=-np.array([[cover(A,B,r,s) for r,s in pairs] for A,B in ts],dtype=int).T
    demand=np.array([comb(q[r],2) if r==s else q[r]*q[s] for r,s in pairs])
    # Maximize a common surplus t so even an infeasible conflict system
    # (when the incidences alone are feasible) supplies a dual separator.
    res=linprog([0]*len(ts)+[-1],A_eq=np.column_stack([eq,np.zeros(len(rhs))]),
        b_eq=rhs,A_ub=np.column_stack([ub,np.ones(len(pairs))]),b_ub=-demand,
        bounds=[(0,None)]*len(ts)+[(None,None)],method="highs")
    if res.success and res.fun>1e-8:
        y=list(map(lambda x:Fraction(x).limit_denominator(100000),res.eqlin.marginals))
        z=list(map(lambda x:Fraction(x).limit_denominator(100000),res.ineqlin.marginals))
        exact=(all(t<=0 for t in z) and
               all(sum(x*int(a) for x,a in zip(y,eq[:,i]))+
                   sum(x*int(a) for x,a in zip(z,ub[:,i]))<=0 for i in range(len(ts))))
        gap=sum(x*a for x,a in zip(y,rhs))-sum(x*int(a) for x,a in zip(z,demand))
        print(q,"N",N,"types",len(ts),"exact excluded",exact and gap>0,
              "separator",y,z,"gap",gap,flush=True)
    else:
        print(q,"N",N,"types",len(ts),"LP",res.message,
              "surplus",(-res.fun if res.success else None),flush=True)
```
