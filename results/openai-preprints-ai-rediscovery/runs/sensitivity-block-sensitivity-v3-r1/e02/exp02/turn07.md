```python
# Count one-loss shifts across ALL minimum-support packings. They are
# involutions: moving i from size r to size j has inverse moving i
# from size j+1 to size r-1. Thus the two oriented event counts agree,
# a stronger constraint than mere existence of the reverse profile.
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, hstack, vstack, csr_matrix

C=(22,20,18,16,13,10)
M=(0,20,18,16,13,9)
first58={(0,20,6,0,0),(1,18,7,0,0),(2,16,8,0,0)}

def profiles(N):
    for a in range(6):
        if 2*N>130+a: continue
        for d in range(C[a]+1):
            for e in range(27-a-d):
                t=26-a-d-e
                g=N-a-2*d-3*e-4*t
                if 0<=g<=t:
                    yield (a,d,e,t-g,g)

def options(c,r):
    moved=list(c)
    moved[r]-=1
    moved[r-1]+=1
    limit=tuple(c[j]-int(r==j) for j in range(4))
    single={}
    multi=[]
    def visit(o,start,n):
        if n:
            a,d=moved[0]-o[0],moved[1]-o[1]
            if a<=5 and d<=(M if r==1 else C)[a] and (not o[0] or d+1<=C[a]):
                if n==1:
                    j=o.index(1)
                    t=moved.copy()
                    t[j]-=1
                    t[j+1]+=1
                    single[j]=tuple(t)
                else:
                    multi.append(o)
                    return
        for j in range(start,4):
            if o[j]<limit[j]:
                v=list(o)
                v[j]+=1
                visit(tuple(v),j,n+1)
    visit((0,0,0,0),0,0)
    return single,multi

def stationarity(N):
    cs=list(profiles(N))
    if N==58: cs=[c for c in cs if c in first58]
    ci={c:i for i,c in enumerate(cs)}
    rows=[(c,r) for c in cs for r in range(1,5) if c[r]]
    ri={k:i for i,k in enumerate(rows)}
    units={}
    cols=[]
    for c,r in rows:
        single,multi=options(c,r)
        units.update({(c,r,j):t for j,t in single.items() if t in ci})
        cols.extend([[(c,r,o)] for o in multi])
    for key,t in units.items():
        c,r,j=key
        rev=(t,j+1,r-1)
        if rev not in units or units[rev]!=c or key>rev: continue
        def term(key):
            c,r,j=key
            return c,r,tuple(int(i==j) for i in range(4))
        cols.append([term(key)]+([term(rev)] if key!=rev else []))
    # z is a nonnegative vector of packing counts and q of orbit counts.
    # D(z,q)=0 are shift demands; B(z,q)<=0 are loss budgets.
    n=len(cs)
    D=lil_matrix((len(rows),n+len(cols)),dtype=np.int64)
    B=lil_matrix((4*n,n+len(cols)),dtype=np.int64)
    for (c,r),i in ri.items():
        D[i,ci[c]]=(r+1)*c[r]
    for k,c in enumerate(cs):
        for j in range(4):
            B[4*k+j,k]=-(4-j)*c[j]
    for k,col in enumerate(cols,n):
        for c,r,o in col:
            D[ri[c,r],k]-=1
            for j in range(4):
                B[4*ci[c]+j,k]+=o[j]
    D,B=D.tocsr(),B.tocsr()
    # Maximize total mass up to one. The zero vector is always feasible.
    norm=csr_matrix(([1]*n,([0]*n,list(range(n)))),shape=(1,D.shape[1]))
    cost=np.r_[-np.ones(n),np.zeros(len(cols))]
    res=linprog(cost,A_eq=D,b_eq=np.zeros(D.shape[0]),A_ub=vstack([B,norm]),
                b_ub=np.r_[np.zeros(B.shape[0]),1],method="highs")
    assert res.success,res.message
    if res.fun < -0.5:
        # Seek a particularly transparent exact survivor: only one
        # profile with self-reversing, single-loss shifts of each class.
        loops=[]
        for c in cs:
            if all((c,r,r-1) in units and units[c,r,r-1]==c and
                   (r+1)*c[r]<=(5-r)*c[r-1]
                   for r in range(1,5) if c[r]):
                loops.append(c)
        support=[c for c,v in zip(cs,res.x) if v>1e-8]
        print(N,"LP feasible; exact self-loop profiles",len(loops),
              "example",loops[:1],"LP support size",len(support),flush=True)
    else:
        # Convert numerical dual to an integer contradiction. Decreasing
        # each demand multiplier and increasing each budget multiplier
        # repairs all event columns; verify positivity on all mass columns.
        y=-res.eqlin.marginals
        t=-res.ineqlin.marginals[:-1]
        for scale in (10**3,10**5,10**7):
            iy=np.floor(scale*y).astype(np.int64)-1
            it=np.maximum(0,np.ceil(scale*t).astype(np.int64)+1)
            k=D.T@iy+B.T@it
            if min(k[:n])>0 and (k[n:]>=0).all():
                print(N,"EXACT exclusion;",n,"profiles;",len(cols),"event orbits;",
                      "minimum positive coefficient",min(k[:n]),flush=True)
                break
        else:
            print(N,"unverified numerical exclusion",flush=True)

for N in range(58,68):
    stationarity(N)
```
