```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
import numpy as np

# Simultaneously vary the old masses b+t*1_T (0 <= t < infinity)
# and the new mass x (0 <= x < infinity), for every legal neighborhood.
# Aim for the strict quantitative upper p <= 4/9 - B/(8192*(B+3*t+x)).
seeds = [
    (11,8875137397398728,[5,101,2,3,107,3,1,113,2,5,7],(1,4,7)),
    (10,12608878368396,[101,3,2,107,1,6,8,113,6,8],(0,3,7)),
    (10,28548622101248,[5,101,1,1,5,107,5,2,113,7],(1,5,8)),
    (10,8783055410848,[2,7,8,3,101,107,2,1,8,113],(4,5,9)),
    (13,37197719747015798393920,[5,1,14,5,1,3,37,8,2,6,3,59,4],(2,6,11)),
    (14,473726832595123519279832264,[5,1,5,14,2,6,4,8,8,6,37,59,1,5],(3,10,11)),
    (13,112769092059397035105480,[1,3,7,3,14,1,4,4,7,2,37,4,59],(4,10,12)),
    (10,6590421064352,[5,14,4,3,37,5,6,4,1,59],(1,4,9)),
]
a15 = [[int(min(abs(i-j),15-abs(i-j))>=4) for j in range(15)] for i in range(15)]
code15 = sum(a15[i][j] << (j*(j-1)//2+i) for j in range(15) for i in range(j))
seeds.append((15,code15,[51,10,1,1,10,50,11,1,1,10,50,10,1,1,10],(0,5,10)))

L,Q = 512,262144
eye = np.eye(3,dtype=np.int64)
penalty = np.zeros((3,3),dtype=np.int64)
penalty[0,:] += Q//16384
penalty[:,0] += Q//16384
end = time.monotonic()+234
total = Counter()

def children(V):
    a,b,c = 2*V
    ab,bc,ac = V[0]+V[1],V[1]+V[2],V[0]+V[2]
    return [np.array(x) for x in [(a,ab,ac),(ab,b,bc),(ac,bc,c),(ab,bc,ac)]]

def mixed_ok(C,V):
    # Rows of V are barycentric numerators. Nonpositive mixed coefficients
    # suffice because all products of barycentric coordinates are nonnegative.
    return np.max(V @ C @ V.T,axis=(1,2)) <= 0

def test(k,code,b,tri):
    b = np.array(b,dtype=np.int64)
    B = int(sum(b))
    A = np.zeros((k,k),dtype=np.int64)
    for j in range(k):
        for i in range(j):
            A[i,j] = A[j,i] = (code >> (j*(j-1)//2+i)) & 1
    assert all(A[i,j] for i,j in it.combinations(tri,2))
    masks = np.arange(1<<k)
    ok = np.ones(len(masks),dtype=bool)
    for i,j,l in it.combinations(range(k),3):
        if A[i,j] and A[i,l] and A[j,l]:
            assert not np.any(A[i] & A[j] & A[l])
            m = (1<<i)|(1<<j)|(1<<l)
            ok &= (masks&m)!=m
    masks = masks[ok]
    bits = (masks[:,None]>>np.arange(k))&1
    # Columns, divided by 3B: original b/B, balanced triangle T, new singleton.
    W = np.zeros((k+1,3),dtype=np.int64)
    W[:k,0] = 3*b
    W[np.array(tri),1] = B
    W[k,2] = 3*B
    den = (3*B)**2
    G = np.zeros((len(masks),k+1,k+1),dtype=np.int64)
    G[:,:k,:k] = A
    G[:,k,:k] = G[:,:k,k] = bits

    # Exact negative-Gram anchor at the equality corner. If a_i is vertex i's
    # three adjacency bits to T, take the Gram of a_i - mean(a_i)*1.
    a = G[:,:,list(tri)]
    d = a.sum(axis=2)
    H3 = 3*(a@a.swapaxes(1,2))-d[:,:,None]*d[:,None,:]
    numer = W.T @ ((3*G+H3)**2-4) @ W
    anchor = -((-Q*numer)//(9*den))+penalty

    stats = Counter()
    unresolved = set()
    def patch(ids,V,depth):
        if not len(ids):
            return
        stats["max depth"] = max(stats["max depth"],depth)
        easy = mixed_ok(anchor[ids],V)
        stats["anchor patches"] += int(easy.sum())
        ids = ids[~easy]
        if not len(ids):
            return
        # The centroid is strictly interior, including for boundary patches.
        masses = W @ V.sum(axis=0)
        sw = np.sqrt(masses/masses.sum())
        gg = G[ids]
        ev,P = np.linalg.eigh(gg*sw[:,None]*sw)
        p = np.sum(np.maximum(ev,0)**2,axis=1)
        if p.max() > 4/9-1e-12:
            j = int(np.argmax(p))
            R = np.rint(10**7*P[j]*np.sqrt(np.maximum(ev[j],0))/sw[:,None]).astype(np.int64)
            K = R.astype(object) @ R.T.astype(object)
            mass = masses.astype(object)
            low = F(int(np.sum(np.outer(mass,mass)*K*(2*10**14*gg[j]-K))),
                    int(sum(masses))**2*10**28)
            if low > F(4,9):
                print("CROSSING",k,code,"mask",int(masks[ids[j]]),"masses",masses.tolist(),
                      "R/10^7",R.tolist(),"exact lower",low,flush=True)
                raise SystemExit
        R = np.rint(L*P*np.sqrt(np.maximum(-ev,0))[:,None,:]/sw[:,None]).astype(np.int64)
        T = Q*gg + R@R.swapaxes(1,2)
        assert int(np.abs(T).max()) < 2**30
        E = (T*T+Q-1)//Q
        assert int(E.max())*den < 2**62
        C = (W.T@E@W+den-1)//den - (4*Q//9) + penalty
        assert int(max(abs(C.min()),abs(C.max()),abs(anchor.min()),abs(anchor.max())))*(2**(depth+1))**2 < 2**62
        ok = mixed_ok(C,V)
        stats["centroid Gram patches"] += len(ids)
        stats["centroid Gram passed"] += int(ok.sum())
        ids,C = ids[~ok],C[~ok]
        if not len(ids):
            return
        if depth == 12:
            unresolved.update(ids.tolist())
            return
        for child in children(V):
            easy = mixed_ok(C,child)
            stats["parent Gram patches"] += int(easy.sum())
            patch(ids[~easy],child,depth+1)

    done = 0
    for start in range(0,len(masks),128):
        if time.monotonic()>end:
            break
        ids = np.arange(start,min(start+128,len(masks)))
        patch(ids,eye,0)
        done += len(ids)
    print("cells/code/T",k,code,tri,"legal",len(masks),"examined",done,
          "both mass parameters certified",done-len(unresolved),
          "unresolved",masks[sorted(unresolved)].tolist()[:15],
          "patch stats",dict(stats),flush=True)
    total["legal"] += len(masks)
    total["examined"] += done
    total["both parameters certified"] += done-len(unresolved)
    total["fully certified cores"] += int(done==len(masks) and not unresolved)

for seed in seeds:
    test(*seed)
print("SUMMARY",dict(total),"target 4/9 - B/(8192*(B+3*t+x))")
```
