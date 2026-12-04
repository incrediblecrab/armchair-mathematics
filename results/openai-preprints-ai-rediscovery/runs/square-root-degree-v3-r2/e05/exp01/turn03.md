```python
from math import comb
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def vertex_types(n,m):
    types=[]
    for d in range(12):
        for s in range(m-d+1):
            u=m-d-s
            if all(d*C(n-7,j-1)+u*C(n-8,j-2) <= C(n-1,j)
                   and s*C(n-7,j-2)+u*C(n-8,j-2) <= C(n-1,j)
                   for j in range(n)):
                types.append((d,s))
    return types

# Measure on "one positive neighbor": condition on v positive, h positives
# in N(v), and j positives outside N[v]. Every edge through v has a distinct
# other endpoint in N(v). Its five negatives are distributed between groups.
# Other edges are counted by the numbers of their endpoints/negatives in N(v).
# Compute local fractional feasibility with ALL three layers {v},N(v),outside.
def rooted(n,m,d):
    l=n-1-d
    # status at root: 1=positive, -1=negative, 0=free.
    T=[(r,p,b) for r in (1,-1,0) for p in range(3) for b in range(6)
       if p<=2-(r==1) and b<=5-(r==-1) and
       (r!=1 or p==1) and p+b<=d and
       2-(r==1)-p+5-(r==-1)-b<=l]
    def prob(n,h,p,b):
        return C(n-p-b,h-p)/C(n,h)
    ub=[]; rhs=[]
    for v in (1,-1):
        for h in range(d+1):
            for j in range(l+1):
                ub.append([(r!=-v)*prob(d,h,p,b)*
                           prob(l,j,2-(r==1)-p,5-(r==-1)-b)
                           for r,p,b in T])
                rhs.append(1)
    # The d patterns through the root conflict pairwise on their other endpoints.
    ub.append([-b*(r==1) for r,p,b in T]); rhs.append(-C(d,2))
    E=[[1]*len(T),[int(r==1) for r,p,b in T]]
    neg=np.array([int(r==-1) for r,p,b in T])
    def opt(c):
        return linprog(c,A_ub=ub,b_ub=rhs,A_eq=E,b_eq=[m,d],bounds=(0,None),method="highs")
    lo=opt(neg)
    if not lo.success: return []
    hi=opt(-neg)
    return list(range(int(np.ceil(lo.fun-1e-7)),1+int(np.floor(-hi.fun+1e-7))))

m=53
for n in range(20,35):
    T=vertex_types(n,m)
    T2=[]
    for d in sorted(set(d for d,s in T)):
        S=rooted(n,m,d)
        T2.extend((d,s) for s in S if (d,s) in T)
    def solve(T):
        if not T: return None
        E=np.array([[1,d,s] for d,s in T]).T
        z=linprog([-d*s for d,s in T],A_eq=E,b_eq=[n,2*m,5*m],bounds=(0,None))
        return round(-z.fun,2) if z.success else None
    print(n,"pair capacity (need 1378)",solve(T),solve(T2),
          "root degrees",sorted(set(d for d,s in T2)),flush=True)
```
