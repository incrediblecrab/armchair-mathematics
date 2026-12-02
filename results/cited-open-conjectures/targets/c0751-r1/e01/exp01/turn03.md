```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from fractions import Fraction
import sympy as sp
import numpy as np
from scipy.optimize import linprog

S8 = [(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)] +
            [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1] +
            [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

# Group exact nonvertical-column secants by their direction in the footprint.
# If only two footprint pairs have this direction, an unmatched extremal
# lifted slope gives exactly one tied pair for a generic perpendicular normal:
# the number of levels then equals |S|-1. Thus both maximal lifted slopes
# agree, and both minimal slopes agree. Their difference gives the width
# equation below; their sum gives the column-midpoint equation.
def matrices(F):
    F=sorted(F,key=lambda p:(p[1],p[0]))
    n=len(F); sec=defaultdict(list)
    for i,j in combinations(range(n),2):
        a=F[j][0]-F[i][0]; b=F[j][1]-F[i][1]
        g=gcd(a,b)
        sec[a//g,b//g].append((i,j,g))
    W=[]; C=[]; labels=[]
    for d,ls in sorted(sec.items()):
        if len(ls)!=2: continue
        (i,j,g),(h,l,t)=ls
        w=[0]*n; c=[0]*n
        for v in (i,j): w[v]+=t
        for v in (h,l): w[v]-=g
        c[i]-=t; c[j]+=t; c[h]+=g; c[l]-=g
        W.append(w); C.append(c); labels.append((d,(i,j,g),(h,l,t)))
    return F,sp.Matrix(len(W),n,sum(W,[])),sp.Matrix(len(C),n,sum(C,[])),labels

def rational(v):
    return [Fraction(float(t)).limit_denominator(100000) for t in v]

def analyze(name,F,verbose=False):
    F,W,C,labs=matrices(F)
    n=len(F)
    # The apex is the sole site in the y=2 row of both prescribed shadows.
    W=W.col_join(sp.eye(n)[-1,:])
    rank=W.rank()
    print(name,"twice-determined directions",len(labs),"width rank including apex",rank,
          "midpoint rank",C.rank(),"columns",n,flush=True)
    if verbose:
        print("column order",F,"twice directions",labs,flush=True)
        print("width kernel:",[list(v) for v in W.nullspace()],flush=True)
    # Compute which widths CAN be positive subject only to these equations.
    # A numerical LP only proposes witnesses. Verify each primal solution or
    # Farkas multiplier over Q, so every reported classification is exact.
    M=np.array(W.tolist(),dtype=float); zero=[]; live=[]; unknown=[]
    for j in range(n):
        cost=np.zeros(n);cost[j]=-1
        r=linprog(cost,A_eq=M,b_eq=np.zeros(M.shape[0]),bounds=(0,1),method="highs")
        if not r.success:
            unknown.append(j);continue
        if r.x[j]>1e-8:
            v=sp.Matrix(rational(r.x))
            if min(v)>=0 and v[j]>0 and W*v==sp.zeros(W.rows,1): live.append(j)
            else: unknown.append(j)
        else:
            # At optimum zero no negative upper-bound dual can contribute:
            # yW + upper_dual <= -e_j, so -yW >= e_j.
            h=sp.Matrix(rational(-r.eqlin.marginals))
            v=W.T*h
            if min(v)>=0 and v[j]>=1: zero.append(j)
            else: unknown.append(j)
    print("forced singleton / possible nonzero / unresolved",len(zero),len(live),len(unknown),
          "singleton counts by y",sorted(Counter(F[i][1] for i in zero).items()),flush=True)
    if verbose or len(live)<=12: print("columns possibly wide",[F[i] for i in live],flush=True)

for name,F in [("S8",S8)]+[("A%d"%k,A(k)) for k in (1,2,3,4,5,8)]:
    analyze(name,F,name in ("S8","A1"))
```
