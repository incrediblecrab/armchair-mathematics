```python
import itertools
from fractions import Fraction as F
import numpy as np

# First certify every member of the sequence, not just its limiting basis.
# Divide B and C/m by k and set x=1/k. Every coordinate is affine in x.
def family(x, label, dual):
    m,h,s,t = 8-x,19-2*x,13-x,10-x
    e,u,v = label
    if dual:
        X,Y = h*u-e*s,h*v-e*t
        a,b = 3*X-2*Y,2*X+5*Y
        return a,b,19*m*e-a-b
    z = h*e+s*u+t*v
    return z+m*(5*u-2*v),z+m*(2*u+3*v),z

for dual in (False,True):
    cap = (lambda x: 152-17*x) if dual else (lambda x: 49-6*x)
    # Both matrices' normalized entries attain their absolute maxima at endpoints.
    # B^T(C/m)=19hm I; after normalization 19(h/k)(m/k) >= 19*17*7.
    bounds = []
    for e in np.eye(3,dtype=int).tolist():
        M = max(abs(y) for x in (0,1) for y in family(x,e,not dual))
        bounds.append(cap(0)*M//(19*17*7))
    n = 0
    for z in itertools.product(*(range(-i,i+1) for i in bounds)):
        if not any(z):
            continue
        a,b = family(0,z,dual),family(1,z,dual)
        knots = {F(0),F(1)}
        knots.update(F(i,i-j) for i,j in zip(a,b) if i*j<0)
        assert all(sum(map(abs,family(x,z,dual)))>=cap(x) for x in knots)
        n += 1
    witness = (1,1,1) if dual else (-2,1,0)
    # A convex norm below its linear endpoint interpolation, plus the lower bound above.
    assert all(sum(map(abs,family(x,witness,dual)))==cap(x) for x in (0,1))
    print("sequence exact:", "dual numerator/m" if dual else "primal",
          "box",bounds,"labels",n,"attainer",witness,flush=True)
print("k>=1: (m,h,s,t)=(8k-1,19k-2,13k-1,10k-1); product tends to",F(49,19),flush=True)

# Certify the matching upper bound on the triangle-free fixed shape.
# Normalize m=1. Each box has integer lower corner (h,s,t) in units 1/L.
off = np.array(list(itertools.product((0,1),repeat=3)),dtype=np.int64)
uvs = [z for z in itertools.product(range(-2,3),repeat=2) if z>(0,0)]
dvs = sorted(itertools.product(range(-1,5),range(-2,4)),
             key=lambda z: abs(z[0]-1)+abs(z[1]-1))

def check(box,L):
    H,S,T = (box[:,None,:]+off[None,:,:]).transpose(2,0,1)
    live = (10*H[:,-1]>19*L)&(S[:,0]<H[:,-1])&(T[:,0]<H[:,-1])
    counts = [int((~live).sum()),0,0,0]
    box,H,S,T = (v[live] for v in (box,H,S,T))
    if not len(box):
        return box,counts
    P = 3*H.max(1)
    psum = np.zeros_like(H)
    for u,v in uvs:
        f = u*S+v*T
        a,b,c = f+(5*u-2*v)*L,f+(2*u+3*v)*L,f
        k0 = (-np.median(np.stack([a[:,0],b[:,0],c[:,0]]),axis=0).astype(np.int64)//H[:,0])[:,None]
        # Replace the median computation by its integer identity as a cross-check.
        abc = np.stack([a[:,0],b[:,0],c[:,0]])
        assert np.array_equal(k0[:,0],(-(abc.sum(0)-abc.max(0)-abc.min(0)))//H[:,0])
        vals = [np.abs(a+k*H)+np.abs(b+k*H)+np.abs(c+k*H) for k in (k0,k0+1)]
        m0,m1 = (g.max(1) for g in vals)
        P = np.minimum(P,np.minimum(m0,m1))
        if (u,v) in ((1,0),(0,1),(1,1)):
            psum += np.where((m0<=m1)[:,None],vals[0],vals[1])
    # At w=(0,1,0), ||Cw||/m = 10h.
    small = 10*P<=49*L
    tri = np.zeros(len(P),dtype=bool)
    missing = [np.full_like(H,-10**12) for _ in range(3)]
    score = np.full((3,len(P)),-10**12,dtype=np.int64)
    for u,v in dvs:
        X,Y = H*u-S,H*v-T
        a,b = 3*X-2*Y,2*X+5*Y
        cs = (a,b,19*L-a-b)
        mn = [g.min(1) for g in cs]
        tri |= (mn[0]>=0)&(mn[1]>=0)&(mn[2]>=0)
        small |= (P[:,None]*sum(np.abs(g) for g in cs)<=49*L*H).all(1)
        for i in range(3):
            use = (mn[(i+1)%3]>=0)&(mn[(i+2)%3]>=0)&(mn[i]>score[i])
            missing[i][use] = cs[i][use]
            score[i,use] = mn[i][use]
    # On a triangle-free point each selected missing coordinate is negative.
    # If their sum >= 19-8h, then h>19/8 and Q=min ||Cw||/m <= (19+16h)/3.
    # If also 3P <= 16+h, the target reduces to (8h-19)(2h-16)<=0.
    local = (psum<=16*L+H).all(1)&(sum(missing)>=19*L-8*H).all(1)
    counts[1:] = [int(tri.sum()),int((small&~tri).sum()),int((local&~small&~tri).sum())]
    return box[~(small|tri|local)],counts

parents = np.array(list(itertools.product((1,2),range(3),range(3))),dtype=np.int64)
for depth in range(14):
    L = 1<<depth
    keep,totals = [],np.zeros(4,dtype=np.int64)
    for i in range(0,len(parents),64):
        group = parents[i:i+64]
        boxes = group if depth==0 else (2*group[:,None,:]+off[None,:,:]).reshape(-1,3)
        rem,counts = check(boxes,L)
        assert len(rem)+sum(counts)==len(boxes)
        if len(rem):
            keep.append(rem)
        totals += counts
    parents = np.concatenate(keep) if keep else np.empty((0,3),dtype=np.int64)
    print("depth",depth,"excluded domain/triangle/direct/local",totals.tolist(),
          "remaining",len(parents),flush=True)
    if not len(parents):
        print("CERTIFIED: triangle-free fixed-shape supremum is exactly 49/19.",flush=True)
        break
    if len(parents)>100000:
        print("unresolved sample",parents[::max(1,len(parents)//8)][:8].tolist(),"denom",L)
        break
```
