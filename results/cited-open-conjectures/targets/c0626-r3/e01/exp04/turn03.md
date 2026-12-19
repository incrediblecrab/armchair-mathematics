```python
import itertools as it
import time
from functools import lru_cache
import numpy as np

# Screen every effective coefficient pattern at r=10. A core that misses
# length 21 must fail both axis tests, irrespective of W and the type cap.
r, m, n = 10, 21, 243
t0 = time.monotonic()
d = np.arange(n)[:,None] // (3**np.arange(5)) % 3
neg = ((-d % 3) @ (3**np.arange(5))).astype(int)
sub = [[3*((t//3-s//3)%3)+(t%3-s%3)%3 for s in range(9)] for t in range(9)]
transforms = [
    [3*((a*x)%3)+(b*y)%3 if not swap else 3*((b*y)%3)+(a*x)%3
     for a,b in it.product(range(3),repeat=2)]
    for x,y,swap in it.product((1,2),(1,2),(False,True))]
patterns = []
for ab in it.combinations_with_replacement(range(9),r):
    if not any(t//3 for t in ab) or not any(t%3 for t in ab):
        continue
    if all(tuple(sorted(f[t] for t in ab)) >= ab for f in transforms):
        patterns.append(ab)
print("effective coefficient orbits:",len(patterns),flush=True)

@lru_cache(None)
def half(ab):
    if not ab:
        A = np.zeros((2,3,3,1), dtype=np.uint32)
        A[:,0,0,0] = (1,1<<m)
        return A
    P = half(ab[:-1])
    a,b = divmod(ab[-1],3)
    p = P.shape[-1]
    B = np.zeros((2,3,3,3*p),dtype=np.uint32)
    for y,z in it.product(range(2),repeat=2):
        T = np.roll(P,(a*y,b*z),axis=(1,2))
        for c in range(3):
            k = y+z+(y+z-c)%3
            B[0,:,:,c*p:(c+1)*p] |= T[0] << k
            B[1,:,:,c*p:(c+1)*p] |= T[1] >> k
    return B

@lru_cache(None)
def block(ab):
    ix = np.flatnonzero(np.logical_and.reduce(
        [np.ones(n,bool)]+[d[:,i]<=d[:,i+1] for i in range(4) if ab[i]==ab[i+1]]))
    T = half(ab).reshape(2,9,n)
    # Include -u at the same representative slot; its digits need not be sorted.
    return ix,T[:,:,ix],T[:,:,neg[ix]]

def axisholes(L,R,target):
    ix,A,Am = L
    jx,B,Bm = R
    opp = 3*((-target//3)%3) if target==3 else 2
    assert (target,opp) in ((3,6),(1,2))
    order = [s for s in range(9) if np.any(A[0,s]) and np.any(B[1,sub[target][s]])]
    if not order:
        raise AssertionError("an effective axis must have an attainable coefficient total, up to sign")
    s = order[0]
    i,j = np.nonzero((A[0,s,:,None] & B[1,sub[target][s],None,:])==0)
    # Zero correction cannot attain odd length, and is not an independent direction.
    keep = (i!=0)|(j!=0)
    i,j = i[keep],j[keep]
    for X,Y,t,seq in ((A,B,target,order[1:]),(Am,Bm,opp,range(9))):
        for s in seq:
            if not len(i):
                return np.empty(0,dtype=int)
            keep = (X[0,s,i] & Y[1,sub[t][s],j])==0
            i,j = i[keep],j[keep]
    return ix[i]+n*jx[j]

# If all nonzero coefficients on an axis equal 2 and there is only one,
# total 1 need not exist; handle that sign by the same general test.
def safeaxis(L,R,target):
    opp = {1:2,3:6}[target]
    if not any(np.any(L[1][0,s]) and np.any(R[1][1,sub[target][s]]) for s in range(9)):
        i,j = np.indices((len(L[0]),len(R[0])))
        i,j = i.ravel()[1:],j.ravel()[1:]
        for s in range(9):
            keep=(L[2][0,s,i] & R[2][1,sub[opp][s],j])==0
            i,j=i[keep],j[keep]
        return L[0][i]+n*R[0][j]
    return axisholes(L,R,target)

stats = [0,0,0]
unresolved = []
for k,ab in enumerate(patterns,1):
    L,R = block(ab[:5]),block(ab[5:])
    U = safeaxis(L,R,3)
    if not len(U):
        stats[0] += 1
    else:
        V = safeaxis(L,R,1)
        if not len(V):
            stats[1] += 1
        else:
            stats[2] += 1
            unresolved.append((ab,len(U),len(V),U[:3].tolist(),V[:3].tolist()))
    if k%1000==0:
        print("processed",k,"axis dispositions",stats,"seconds",round(time.monotonic()-t0,1),flush=True)
    if time.monotonic()-t0>258:
        break
print("processed:",k,"of",len(patterns),"; eliminated by U, by V, not eliminated:",stats)
print("first unresolved (codes 3a+b, orbit-list sizes, sample U,V encodings):",unresolved[:15])
print("largest unresolved orbit-list products:",sorted(unresolved,key=lambda e:-e[1]*e[2])[:5])
```
