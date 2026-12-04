```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1: v|={u^i for u in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H=[[s for s in fl if rk[s]==i] for i in range(1,5)]
ids={f:i for i,f in enumerate(fl)}
I={(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)]
   for p,b in combinations(fl,2) if sub(p,b)}
n=len(fl); rows=[]; rhs=[]
def row(terms,b=0):
    d=Counter()
    for i,v in terms: d[i]+=v
    rows.append(d); rhs.append(b)
def eq(terms): row(terms); row([(j,-v) for j,v in terms])
def new():
    global n
    n+=1
    return n-1
root=new(); incoming=defaultdict(list); incoming[0,E].append(root)
caps={}
for (p,b),gs in sorted(I.items(),key=lambda t:rk[t[0][0]]-rk[t[0][1]]):
    incoming_here=[(j,1) for j in incoming[p,b]]
    if not gs:
        row([(ids[p],1),(ids[b],-1)])
    elif rk[b]-rk[p]==2:
        # Demands on disjoint atoms leave this much total spare mass.
        row(incoming_here+[(ids[g],1) for g in gs]+[(ids[p],1-len(gs)),(ids[b],-1)])
    else:
        atoms=[g for g in gs if rk[g]==rk[p]+1]
        js=[new() for a in atoms]
        eq([(j,1) for j in js]+[(ids[p],1),(ids[b],-1)])
        flows=[]
        for g in gs:
            f=new(); flows.append(f)
            cap=[(j,1) for a,j in zip(atoms,js) if sub(a,g)]+[(ids[p],1),(ids[g],-1)]
            caps[p,g,b]=cap
            row([(f,1)]+[(j,-v) for j,v in cap])
            if rk[g]-rk[p]>=2: incoming[p,g].append(f)
            if rk[b]-rk[g]>=2: incoming[g,b].append(f)
        row(incoming_here+[(f,-1) for f in flows])
for h in H: row([(ids[h],1)],7)
for l in L:
    for r in R:
        if rk[l|r]==5: row([(ids[l],1),(ids[r],1)],7)
for T in combinations(L,3):
    if all(not(x&y) for x,y in combinations(T,2)): row([(ids[x],1) for x in T],7)
ii=[];jj=[];vv=[]
for i,d in enumerate(rows):
    for j,w in d.items():
        if w: ii.append(i);jj.append(j);vv.append(w)
A=coo_matrix((vv,(ii,jj)),shape=(len(rows),n),dtype=np.int64).tocsr()
b0=np.array(rhs,dtype=np.int64)
obj=np.zeros(n,dtype=np.int64); obj[root]=-1
print("interval-split flow matrix",A.shape,A.nnz,flush=True)

# Exact fixed-pattern certificates. A nonzero interval flow recursively
# selects a positive split and both children; conversely a positive
# split tree can send sufficiently small flow through every used split.
def run(l,c,r,y,h):
    Y={g:c for g in R if sub(l,g)}
    Y[r]=y
    bh={g:max([0]+[v for f,v in Y.items() if sub(f,g)]) for g in H}
    bh[h]=4
    lo=np.zeros(n,dtype=np.int64); hi=np.full(n,8,dtype=np.int64)
    lo[ids[E]]=8
    for f in [0]+P: hi[ids[f]]=0
    for f in L: hi[ids[f]]=4-c
    lo[ids[l]]=hi[ids[l]]=c
    for f in R:
        hi[ids[f]]=Y.get(f,2)
        if f in Y: lo[ids[f]]=hi[ids[f]]
    for f in H:
        lo[ids[f]]=bh[f]
        hi[ids[f]]=4 if bh[f]==4 else 3
    res=linprog(obj,A_ub=A,b_ub=b0,bounds=list(zip(lo,hi)),method="highs")
    tag=(l,c,r,y,h)
    if not res.success:
        from scipy.sparse import hstack,csr_matrix
        Aa=hstack([A,csr_matrix(-np.ones((len(rows),1)))],format='csr')
        res=linprog(np.r_[np.zeros(n),1],A_ub=Aa,b_ub=b0,bounds=list(zip(lo,hi))+[(0,None)],method="highs")
        assert res.success
        kind="phase-I infeasibility"; target=np.zeros(n,dtype=np.int64)
    else:
        kind="flow optimum"; target=obj
    w=[Fraction(float(max(0,-v))).limit_denominator(10000) for v in res.ineqlin.marginals]
    den=lcm(*(x.denominator for x in w))
    if den>10**9: print(tag,kind,"large rationalization",den,flush=True);return
    lam=np.array([int(x*den) for x in w],dtype=np.int64)
    v=den*target+A.T@lam
    cert=Fraction(int(np.minimum(v*lo,v*hi).sum()-b0@lam),den)
    if kind.startswith("phase"):
        assert cert>0
        print(tag,kind,"exact contradiction",cert,flush=True);return
    print(tag,kind,"exact upper bound",-cert,"LP",round(-res.fun,6),flush=True)
    if cert==0: return
    integ=np.zeros(n,dtype=np.uint8); integ[:len(fl)]=1
    rr=milp(obj,integrality=integ,bounds=Bounds(lo,hi),constraints=LinearConstraint(A,-np.inf,b0),
            options={"time_limit":20,"mip_rel_gap":0.0})
    print("integer-flow search",rr.message,None if rr.x is None else -rr.fun,flush=True)
    if rr.x is not None and -rr.fun>1e-8:
        z={f:round(rr.x[ids[f]]) for f in fl}
        print("candidate positive heights",[(f,z[f]) for f in fl if z[f]],flush=True)
for t in ((3,4,28,3,46),(129,4,14,3,23),(3,3,28,4,46),(129,3,14,4,23)):
    run(*t)
```
