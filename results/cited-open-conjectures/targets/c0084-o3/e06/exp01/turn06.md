```python
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
from functools import reduce
from collections import Counter

# Coordinates of top and base translations in their respective dominant
# chambers. u,v are the two dominance slacks (simple-coroot coordinates).
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
vs=((2,-3),(-1,2),(-1,3),(1,0),(1,-1),(0,1))
N=roots+tuple((-p,-q) for p,q in roots)
short={roots[i] for i in (0,2,3)}
def H(i,A,B):
    return 2*A+B if roots[i%6] in short else 3*A+2*B
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def sl(A,B,C,D): return 2*(A-C)+B-D,3*(A-C)+2*(B-D)
def radii(A,B,C,D):
    return tuple(min(Q(H(i,A,B)-p*C-q*D,p*s+q*t)
                     for i,(p,q) in enumerate(N) if p*s+q*t>0)
                 for s,t in vs)
def surplus(A,B,C,D):
    u,v=sl(A,B,C,D)
    return 2*(sum(radii(A,B,C,D))-u-v)
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))
def ext(ineq):
    rays=set()
    for rows in combinations(ineq,3):
        vec=[(-1)**i*det3(*(r[:i]+r[i+1:] for r in rows)) for i in range(4)]
        d=reduce(gcd,vec,0)
        if not d: continue
        for sign in (-1,1):
            t=tuple(sign*k//d for k in vec)
            if all(dot(r,t)>=0 for r in ineq): rays.add(t)
    return sorted(rays)
U=(2,1,-2,-1); V=(3,2,-3,-2)
pos=[tuple(int(i==j) for i in range(4)) for j in range(4)]
RR=set()
for sign in (-1,1):
    rr=ext(pos+[U,V,tuple(sign*(i-j) for i,j in zip(U,V))])
    RR.update(rr)
    print("extreme rays",sign,[(r,sl(*r),str(surplus(*r))) for r in rr])
slope=min(surplus(*r)/min(sl(*r)) for r in RR if min(sl(*r))>0)
assert all(surplus(*r)>=slope*min(sl(*r)) for r in RR)
print("certified continuous lower bound: surplus >=",slope,"* min(u,v)")

# Compute one uniform *integer* error bound: for each chamber seed and
# base orientation sum the six losses from shrinking the destination
# polygons. The continuous endpoint with outward parameter k can lose
# at most max_i (outer_i-actual_i)/(N_i.v), separately at the two ends.
# For integer endpoints, if the ideal chord is [L,U] its shrunken chord
# contains [ceil(L+lossL),floor(U-lossU)] intersected with Z: count
# strictly greater than U-L-lossL-lossU-1, even if this number is negative.
E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(a,b): return (1,0,0,1,a,b)
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
fi={f[:4]:k for k,f in enumerate(F)}
rm=[(1-p*a,-p*b,-q*a,1-q*b,0,0) for (a,b),(p,q) in zip(roots,vs)]
dest=[[fi[mul(r,h)[:4]] for r in rm] for h in F]
import numpy as np
G=[E]; ids={E:0}; lens=[0]; parents=[None]
for u,g in enumerate(G):
    if lens[u]==54: break
    for j,s in enumerate(S):
        h=mul(g,s)
        if h not in ids:
            ids[h]=len(G); G.append(h); lens.append(lens[u]+1); parents.append((u,j))
R=[[ids.get(mul(g,s),-1) for s in S] for g in G]
HD=np.full((len(G),12,12),-30000,dtype=np.int32); HD[0,0,:]=0
down=[()]
for v in range(1,len(G)):
    u,j=parents[v]
    D=(u,)+tuple(R[k][j] for k in down[u])
    down.append(D)
    C=[k for k in D if lens[k]+1==lens[v]]
    HD[v]=HD[C].max(axis=0)
    a,b,c,d,p,q=G[v]; m=fi[a,b,c,d]
    HD[v,m]=np.maximum(HD[v,m],[i*p+j*q for i,j in N])
dots=np.array([[dot(n,v) for n in N] for v in vs])
scale=lcm(*(abs(int(k)) for k in dots.ravel() if k))
K=Counter(); worst=None
for A,B in product(range(4),repeat=2):
    if max(A,B)!=3: continue  # all the remaining templates are finite
    for f,g in product(F,repeat=2):
        if min(12*A+g[0]+g[1],12*B+g[2]+g[3])<=0: continue
        w=ids[mul(f,mul(tr(A,B),g))]
        assert np.min(HD[w])>-30000
        losses=np.array([H(i,A,B) for i in range(12)])-HD[w]
        assert losses.min()>=0
        # The spherical polygon is finite-W-invariant, so the bound for
        # a point in any chamber uses the same continuous surplus.
        L=losses[np.array(dest)]
        total=np.zeros(12,dtype=int)
        for s in (-1,1):
            J=s*dots
            total+=np.where(J>0,(scale*L)//np.maximum(1,J),0).max(axis=2).sum(axis=1)
        err=Q(int(max(total)),scale)+6+lens[w]-10*A-6*B
        K[err]+=1
        if worst is None or err>worst[0]: worst=(err,A,B,w)
print("integer versus continuous: q > surplus - K, max K =",worst,
      "templates",sum(K.values()),"K distribution",sorted(K.items()))
print("necessary min(u,v) bound for q=0 on EVERY infinite template:",
      "min(u,v) <",worst[0]/slope)
```
