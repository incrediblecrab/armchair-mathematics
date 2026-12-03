```python
import numpy as np
from itertools import permutations
from math import comb

# For three lifted rows D=LQ, row k is nonpositive outside column k.
# If all three diagonal entries are positive, a mixture exists iff det D <= 0.
def lifted_test(D):
    single = (D <= 0).all(axis=2).any(axis=1)
    a,b,c = D[:,0,:].T
    d,e,f = D[:,1,:].T
    g,h,k = D[:,2,:].T
    assert np.all(np.maximum.reduce([b,c,d,f,g,h]) <= 0)
    det = a*(e*k-f*h) - b*(d*k-f*g) + c*(d*h-e*g)
    return single, single | (det <= 0)

def bound(B,p):
    # B contains only offset cardinalities, not the offsets themselves.
    U = np.empty_like(B)
    L = np.zeros_like(B)
    for i in range(3):
        for j in range(3):
            x = B[:,i,j]
            m = np.maximum(B[:,i,i],B[:,j,j])
            ball = 2*x if i == j else np.where(x>0, np.minimum(p,x+m), 0)
            for k in range(3):
                u,v = B[:,i,k],B[:,k,j]
                ball = np.maximum(ball,np.where((u>0)&(v>0),np.minimum(p,u+v-1),0))
            U[:,i,j] = 2*x-ball
    for k in range(3):
        i,j = [t for t in range(3) if t!=k]
        x,y = B[:,i,j],B[:,j,i]
        both = np.minimum(x,y) > np.maximum(B[:,i,i],B[:,j,j])
        L[:,k,i] = both | (x<=y)
        L[:,k,j] = both | (y<=x)
    return lifted_test(L @ U)

for p in (3,5,7):
    m = (p-1)//2
    pairs = [(x,y) for x in range(p+1) for y in range(p-x+1)]
    edge = np.array(pairs, dtype=np.int32)
    ew = np.array([comb(p,x)*comb(p-x,y) for x,y in pairs],dtype=np.int64)
    iw = np.array([comb(m,s)*2**s for s in range(m+1)],dtype=np.int64)
    size = (m+1)**3 * len(pairs)**3
    cats = np.zeros((2,3), dtype=np.int64)
    canonical_unresolved = normalized_reps = largest = 0
    power = (p+1)**np.arange(9,dtype=np.int64)
    for lo in range(0,size,16384):
        t = np.arange(lo,min(lo+16384,size))
        B = np.empty((len(t),3,3),dtype=np.int32)
        mult = np.ones(len(t),dtype=np.int64)
        active = np.zeros(len(t),dtype=np.int32)
        for i in range(3):
            s = t % (m+1)
            t //= m+1
            B[:,i,i] = s
            mult *= iw[s]
        for i,j in [(0,1),(0,2),(1,2)]:
            a = t % len(pairs)
            t //= len(pairs)
            B[:,i,j],B[:,j,i] = edge[a].T
            mult *= ew[a]
            active += ew[a]>1
        single, mix = bound(B,p)
        for k,sel in enumerate((single,mix & ~single,~mix)):
            cats[:,k] += [np.count_nonzero(sel),mult[sel].sum()]
        if p in (3,5) and (~mix).any():
            F = B[~mix]
            code = F.reshape(-1,9) @ power
            can = np.ones(len(F),dtype=bool)
            for perm in permutations(range(3)):
                can &= code <= F[:,perm,:][:,:,perm].reshape(-1,9) @ power
            canonical_unresolved += int(can.sum())
            # On up to two nonconstant cross pairs, normalize shifts independently
            # (two distinct edges form a forest). At p=3,5 any nonempty oriented
            # internal set has trivial multiplicative stabilizer, so fix one too.
            W = mult[~mix][can]
            div = p**np.minimum(active[~mix][can],2)
            div *= np.where(F[can].diagonal(axis1=1,axis2=2).any(axis=1),p-1,1)
            assert np.all(W % div == 0)
            trials = W // div
            normalized_reps += int(trials.sum())
            largest = max(largest,int(trials.max(initial=0)))
    assert sum(cats[0]) == size and sum(cats[1]) == 3**(3*m+3*p)
    print("p =",p,"degree patterns [single,mix-only,unresolved]:",cats[0].tolist(),
          "labelled assignment weights:",cats[1].tolist())
    if p in (3,5):
        print("unresolved after layer-permuting degree patterns:",canonical_unresolved,
              "normalized exact trials:",normalized_reps,"largest batch:",largest)
```
