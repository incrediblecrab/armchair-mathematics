```python
import math, itertools
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog

# Test all 13 templates from turn 5 WITHOUT tying coefficients on rotations,
# or even bounding their magnitudes. Their Walsh span consists exactly of
# masks choosing zero/one bit per pin and exactly one endpoint per pair.
n,d=15,7
N=1<<n
def pins(seq): return [(i,-1) for i in seq]
templates=[
    pins(range(7)), pins(range(7,14)),
    pins([0,2,4,7,9,11,14]), pins([0,1,7,8,10,12,14]),
    pins([0,3,7,9,10,11,12]), pins([1,4,6,8,9,12,13]),
    pins([0,1,8,10,12,14])+[(4,13)],
    pins([1,3,7,11,14])+[(4,9),(6,12)],
    pins([0,8,10,14])+[(2,11),(4,13),(6,9)],
    pins([1,7,14])+[(0,10),(3,12),(4,11),(6,9)],
    pins([9,14])+[(0,10),(1,12),(2,8),(3,11),(6,13)],
    pins([14])+[(i,7+(2*i+1)%7) for i in range(6)],
    [(i,7+(3*i)%7) for i in range(7)],
]
def rot(i,r):
    return i if i in (-1,14) else 7*(i//7)+(i%7+r)%7
def shift(x):
    return (x&16384)|((x<<1)&126)|((x>>6)&1)|((x<<1)&16128)|((x>>6)&128)
seen=set(); reps=[]; weights=[]
for x in range(N):
    if x in seen: continue
    orbit={x}; y=shift(x)
    while y!=x:
        orbit.add(y); y=shift(y)
    seen.update(orbit); reps.append(x); weights.append(len(orbit))
R=np.array(reps); W=np.array(weights,dtype=np.int64)
w=np.array([i.bit_count() for i in range(N)])
a=np.array([(i&127).bit_count() for i in range(N)])
b=np.array([((i>>7)&127).bit_count() for i in range(N)])
z=np.arange(N)>>14
H=16-2*w[R]
def ft(v):
    u=v.astype(np.int64)
    for k in range(n):
        tmp=u.reshape(-1,2,1<<k)
        l=tmp[:,0].copy(); r=tmp[:,1].copy()
        tmp[:,0]=l+r; tmp[:,1]=l-r
    return u[R]
allowed=np.zeros(N,dtype=bool)
def add(t):
    for j in range(7):
        S=[0]
        for i,k in t:
            p=1<<rot(i,j)
            q=0 if k<0 else 1<<rot(k,j)
            S=[s|h for s in S for h in (p,q)]
        allowed[S]=True

# Enlargements include arbitrary mixed pin products as well as interblock
# pair products; all 128 sign choices and seven translates each time.
rng=np.random.default_rng(814902)
while len(templates)<110:
    p=int(rng.choice([0,0,0,1,1,2,3,4,5,6,7]))
    A=list(map(int,rng.permutation(7))); B=list(map(int,7+rng.permutation(7)))
    t=list(zip(A[:p],B[:p]))
    t+=pins(rng.choice(A[p:]+B[p:]+[14],size=7-p,replace=False).tolist())
    templates.append(t)

def bound(fine):
    # For any group of unavailable Walsh masks, their character sum is
    # orthogonal to every candidate. Minimize an L1 upper bound by weak
    # duality, then certify it by exact integer arithmetic on ALL rows.
    missing=~allowed
    if fine:
        groups=[(a==i)&(b==j)&(z==k) for i in range(8)
                for j in range(8) for k in (0,1)]
    else:
        groups=[w==j for j in range(n+1)]
    V=np.array([ft(missing&g) for g in groups if np.any(missing&g)])
    lp=linprog(-W*H,A_eq=V*W,b_eq=np.zeros(len(V)),bounds=(-1,1),
               method="highs",options={"time_limit":20})
    if not lp.success:
        print("  dual LP",lp.message,flush=True)
        return
    scale=10**8
    q=np.rint(-scale*lp.eqlin.marginals).astype(np.int64)
    # Check absence of overflow in both integer operations.
    lim=scale*max(abs(H))+sum(abs(int(x))*int(max(abs(v))) for x,v in zip(q,V))
    assert lim*N < 2**63
    ub=F(int(W@abs(scale*H-q@V)),N*scale)
    print("  groups",len(V),"exact upper",ub,"decimal",round(float(ub),8),
          "excludes",ub<F(85,32),flush=True)
    return ub

for it,t in enumerate(templates,1):
    add(t)
    if it not in (4,8,13,24,44,74,110): continue
    print("templates",it,"allowed Walsh masks",sum(allowed),flush=True)
    u=bound(False)
    if u is None or u>=F(85,32): bound(True)
```
