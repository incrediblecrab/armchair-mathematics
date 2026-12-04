```python
from itertools import product
from math import prod
import numpy as np

def red(a,b):
    if 7 in (a,b):
        return (b if a==7 else a) in (3,5,6)
    return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)

R=np.array([[int(red(a,b)) for b in range(8)] for a in range(8)],dtype=np.int16)
M=np.array([[(s>>a)&1 for a in range(8)] for s in range(256)],dtype=np.int16)
bm=[sum((1<<b) for b in range(8) if not red(a,b)) for a in range(8)]
def common(s):
    v=255
    for a in range(8):
        if s>>a&1:v &= bm[a]
    return v
rect=[(s,common(s)) for s in range(1,256) if common(s) and common(common(s))==s]

for m in (6,7):
    n=5*m+3
    cap=np.array([m]*5+[1]*3,dtype=np.int16)
    shape=tuple(int(x)+1 for x in cap)
    size=prod(shape)
    V=np.array(np.unravel_index(np.arange(size),shape),dtype=np.int16).T
    depth=V.sum(axis=1)
    layers=[np.flatnonzero(depth==k) for k in range(n+1)]
    step=[prod(shape[a+1:]) for a in range(8)]
    good=np.ones(size,dtype=bool)
    for a,b in rect:
        good &= ((V@M[a])<=m)|(((cap-V)@M[b])<=m)
    before=V@(1-R)
    C=np.minimum(m,np.minimum(depth,n-depth))
    D=np.minimum(m,np.minimum(depth,n-1-depth))
    cost=np.array([np.maximum(0,C-before[:,a])+
                   np.maximum(0,D-(int(cap@(1-R)[:,a])-1-before[:,a]))
                   for a in range(8)])
    desc=[(a,np.flatnonzero(V[:,a]<cap[a])) for a in range(8)]
    arcs=[[None]*8 for _ in layers]
    for k,S in enumerate(layers[:-1]):
        for a in range(8):
            arcs[k][a]=S[V[S,a]<cap[a]]
    slack=sum(n-e for e in range(1,2*m+1))-(n*(n-1)//2-5*m*m-5*m-2)
    def filter_dag(g):
        f=np.full(size,1000,dtype=np.int16); h=f.copy()
        f[0]=0;h[-1]=0
        for k in range(n):
            for a,I in enumerate(arcs[k]):
                J=I+step[a]; ok=g[I]&g[J]
                I,J=I[ok],J[ok]
                f[J]=np.minimum(f[J],f[I]+cost[a,I])
        for k in reversed(range(n)):
            for a,I in enumerate(arcs[k]):
                J=I+step[a]; ok=g[I]&g[J]
                I,J=I[ok],J[ok]
                h[I]=np.minimum(h[I],h[J]+cost[a,I])
        return g & (f+h<=slack),int(f[-1])
    live,_=filter_dag(good)
    print("m, initial live cut profiles:",m,int(live.sum()),flush=True)
    # Across any split, a submatrix of a left vertices and b right vertices,
    # a,b>m, needs at least (a-m)(b-m) red entries. In fact its row slots
    # are <= min(i,m), i=0..a-1, and its column slots <= min(j+1,m),
    # j=0..b-1 counted from the outside. Only cross edges are labelled.
    # For fixed left selection A, the worst right selection for this inequality
    # includes every type whose red degree into A is less than |A|-m.
    for z in np.flatnonzero(live):
        A=M*V[z]; excess=A.sum(axis=1)-m
        deficit=np.maximum(0,excess[:,None]-A@R)@(cap-V[z])-m*excess
        if np.any((excess>0)&(deficit>0)):live[z]=False
    print("after bipartite submatrix density:",int(live.sum()),flush=True)
    live,mn=filter_dag(live)
    print("reachable after density, minimum loss:",int(live.sum()),mn,flush=True)
    # Stronger: within each induced a-by-b submatrix the endpoint slots
    # are also bounded by its blue degree. The largest possible sum of
    # min(slot cap, degree) matches sorted degrees to sorted capacities.
    # An exhaustive check of type supports is sufficient for a valid filter;
    # no assertion that these supports attain every possible obstruction.
    supports=np.flatnonzero(M.sum(axis=1)>0)
    def degree_filter(L,H):
        rights=M*H
        b=rights.sum(axis=1)
        rights=rights[b>m]; b=b[b>m]
        if len(rights)==0:return False
        # For rows, slots lost at level h are max(0, (#deg<h) - h).
        # For columns (caps 1,2,...), subtract h-1 instead.
        for mask in supports:
            left=M[mask]*L
            a=int(left.sum())
            if a<=m:continue
            cd=left@(1-R)
            rd=rights@(1-R)
            edges=rights@cd
            spare=m*(a+b-m)-edges
            # At most m(m+1) holes need checking from this relaxation only
            # when degrees are very small; compute all levels exactly.
            for h in range(1,m+1):
                spare-=np.maximum(0,(rd<h)@left-h)
                spare-=np.maximum(0,rights@(cd<h)-(h-1))
            if np.any(spare<0):return True
        return False
    # Group by reflection of the five-cycle, which preserves the template.
    refl=[1,0,4,3,2,6,5,7]
    strong=live.copy()
    # Restrict the expensive check to near-balanced cut layers in this run.
    # Exact per-cut conclusions remain sound even if others are left unchecked.
    indices=np.flatnonzero(live & (abs(2*depth-n)<=3))
    for z in indices:
        zr=int(V[z,refl]@np.array(step))
        if zr<z:continue
        if degree_filter(V[z],cap-V[z]):strong[z]=strong[zr]=False
    print("near-middle cut profiles tested, extra excluded:",
          len(indices),int(live.sum()-strong.sum()),flush=True)
    live,mn=filter_dag(strong)
    print("remaining profiles by depth:",
          [int(live[S].sum()) for S in layers],"minimum loss:",mn,flush=True)
```
