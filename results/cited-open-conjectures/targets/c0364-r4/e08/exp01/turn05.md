```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# The 33 gap profiles and multiplicities from the exhaustive three-unit screen.
profiles = {
    11:{31:574,45:397,79:504,124:84},
    13:{31:574,45:266,46:504,79:882,124:336},
    14:{31:630,45:397,46:266,79:882,124:336},
    15:{29:574,30:882,60:714,77:882,78:1386,92:336,108:714},
    19:{29:182,30:184}, 25:{77:252,78:252}, 26:{44:70},
    27:{15:504}, 28:{29:138,60:184}, 30:{28:184},
    49:{31:168}, 56:{79:210}, 57:{15:294}
}
assert sum(sum(x.values()) for x in profiles.values()) == 14742

n=8
points=[(i,j) for i in range(n+1) for j in range(n+1-i)]
idx={p:k for k,p in enumerate(points)}
internal=[k for k,(i,j) in enumerate(points) if i>0 and j>0 and i+j<n]
edges=defaultdict(list)
def triangle(*pts):
    for u,v in combinations(pts,2):
        w=next(p for p in pts if p!=u and p!=v)
        edges[tuple(sorted((u,v)))].append(w)
for i,j in points:
    if i+j<n:
        triangle((i,j),(i+1,j),(i,j+1))
    if i+j<n-1:
        triangle((i+1,j),(i,j+1),(i+1,j+1))
D=[]
for (u,v),opp in sorted(edges.items()):
    if len(opp)==2:
        row=np.zeros(len(points),dtype=int)
        for p in (u,v): row[idx[p]]+=1
        for p in opp: row[idx[p]]-=1
        D.append(row)
D=np.array(D)
assert D.shape==(84,45) and len(internal)==21
# Along these directed sides the hive increments are lambda, mu, nu.
sides=[[(i,0) for i in range(n+1)],[(n-i,i) for i in range(n+1)],
       [(0,i) for i in range(n+1)]]
def equalities(profile):
    E=[]
    for mask,side in zip(profile,sides):
        for i in range(7):
            if not (mask>>i)&1:
                row=np.zeros(len(points),dtype=int)
                for j,v in enumerate((1,-2,1)): row[idx[side[i+j]]]=v
                E.append(row)
    return np.array(E)

def certificate(profile):
    # Seek w>=0, y unrestricted, with w'D=y'E. Every positive w_i
    # then certifies (Dh)_i=0 for EVERY hive with these equal slopes.
    E=equalities(profile)
    a,b=len(D),len(E)
    eq=np.concatenate((D.T,-E.T,np.zeros((len(points),a))),axis=1)
    ub=np.concatenate((-np.eye(a),np.zeros((a,b)),np.eye(a)),axis=1)
    res=linprog(np.r_[np.zeros(a+b),-np.ones(a)],A_eq=eq,b_eq=np.zeros(len(points)),
                A_ub=ub,b_ub=np.zeros(a),bounds=[(0,None)]*a+[(None,None)]*b+[(0,1)]*a,
                method="highs")
    assert res.success, res.message
    v=[Fraction(float(x)).limit_denominator(100000) for x in res.x[:a+b]]
    scale=lcm(*(x.denominator for x in v))
    v=[int(x*scale) for x in v]
    w,y=v[:a],v[a:]
    assert min(w)>=0
    assert all(sum(w[i]*int(D[i,k]) for i in range(a))==
               sum(y[i]*int(E[i,k]) for i in range(b)) for k in range(len(points)))
    active=[i for i in range(a) if w[i]>0]
    # Fixed boundary: differences between any two hives vanish on the
    # boundary and are killed by each certified tight rhombus row.
    rows=D[np.ix_(active,internal)]
    rank=DomainMatrix.from_Matrix(Matrix(rows.tolist())).rank()
    return len(internal)-rank,active,w,y

hist=Counter()
patterns=Counter()
for mm,tab in profiles.items():
    for mn,mult in tab.items():
        p=(12,mm,mn)
        bound,active,w,y=certificate(p)
        hist[bound]+=mult
        patterns[bound]+=1
        print("profile",p,"cases",mult,"certified tight rows",len(active),
              "exact fixed-boundary dimension upper bound",bound)
        if p==(12,11,31):
            print("sample exact certificate, zero-based sorted interior-edge numbering:",
                  "nonzero w",[(i,w[i]) for i in active],"y",y)
print("dimension upper bounds by profile",dict(patterns),"by original case",dict(hist))
if max(hist)<=2:
    print("All 14742 stretching polynomials have degree <=2; H(0),H(1),H(2)=1,3,6 determine the triangular law.")
```
