```python
from itertools import permutations
from collections import Counter
import numpy as np

# Seek x=3y+z, y<=a, z<=b, for m=3a+b at q=9.
# If |y|=t, then |z|=36-3t, z must have coordinate sums divisible
# by 3, and sum(y) mod 3 must equal -sum(z)/3 mod 3.
P = 3**np.arange(15, dtype=np.int64)
n = 3**15
wt = np.zeros(1, dtype=np.uint8)
for _ in range(15):
    wt = np.concatenate((wt, wt+1, wt+2))

def sums(ids):
    C = np.zeros((4,len(ids)), dtype=np.int16)
    for i in range(15):
        d = (ids//P[i]%3).astype(np.int16)
        for j in range(4):
            if (i+1)>>j & 1:
                C[j] += d
    return C

def close(M):
    for p in P:
        T = M.reshape(-1,3,p)
        T[:,1,:] |= T[:,0,:]
        T[:,2,:] |= T[:,1,:]

ids = np.flatnonzero(wt==12)
C = sums(ids)
covered = np.zeros(n, dtype=bool)
covered[ids[np.all(C%3==0,axis=0)]] = True
close(covered)
del ids,C

# Keep one coarse vector a per coordinate-permutation orbit, but
# keep every b. Orbit weights therefore recover labeled counts.
permL = []
for pi in permutations(range(4)):
    dest = [sum(((v>>j)&1)<<pi[j] for j in range(4))-1 for v in range(1,16)]
    def lut(lo,hi):
        k = np.arange(3**(hi-lo),dtype=np.int64)
        return sum((k//P[i-lo]%3)*P[dest[i]] for i in range(lo,hi))
    permL.append((lut(0,7),lut(7,15)))

A,B,W = {},{},{}
for s in (13,14,15,16):
    ids = np.flatnonzero((wt==s)&~covered)
    mask = np.ones(len(ids),dtype=bool)
    fixed = np.zeros(len(ids),dtype=np.int16)
    lo,hi = ids%P[7],ids//P[7]
    for L,H in permL:
        image = L[lo]+H[hi]
        mask &= ids<=image
        fixed += ids==image
    A[s] = ids[mask]
    W[s] = 24//fixed[mask]
    assert W[s].sum()==len(ids)
    B[s] = np.flatnonzero(wt==68-3*s)
del covered,ids,mask,fixed,lo,hi,image

def signature_tables(t, fine, targets):
    ids = np.flatnonzero(wt==(36-3*t if fine else t))
    C = sums(ids)
    if fine:
        ok = np.all(C%3==0,axis=0)
        ids,C = ids[ok],-(C[:,ok]//3)
    keys = ((C%3).T @ np.array([1,3,9,27],dtype=np.int16)).astype(np.uint8)
    out = {s:[] for s in targets}
    for word in (0,1):
        keep = keys//64==word
        T = np.zeros(n,dtype=np.uint64)
        T[ids[keep]] = np.left_shift(np.uint64(1),(keys[keep]%64).astype(np.uint64))
        close(T)
        for s in targets:
            out[s].append(T[targets[s]])
        del T
    return out

ts = (8,9,7,10,6,11,5,4)
Y,Z = {},{}
for t in ts:
    Y[t] = signature_tables(t,False,A)
    Z[t] = signature_tables(t,True,B)

total_left = 0
for s in A:
    a_small = len(A[s])<=len(B[s])
    small,large = (Y,Z) if a_small else (Z,Y)
    ns,nl = sorted((len(A[s]),len(B[s])))
    missed = np.zeros(len(ts),dtype=np.int64)
    examples = []
    for i in range(ns):
        active = None
        for j,t in enumerate(ts):
            u,v = small[t][s]
            U,V = large[t][s]
            if active is None:
                active = np.flatnonzero(((u[i]&U)|(v[i]&V))==0)
            else:
                active = active[((u[i]&U[active])|(v[i]&V[active]))==0]
            if not len(active):
                break
            missed[j] += int(W[s][i])*len(active) if a_small else int(W[s][active].sum())
        if len(active) and len(examples)<2:
            ia,ib = (i,active[0]) if a_small else (active[0],i)
            a,b = int(A[s][ia]),int(B[s][ib])
            examples.append(tuple(map(int,3*(a//P%3)+b//P%3)))
    total_left += int(missed[-1])
    print("coarse weight",s,"orbit reps",len(A[s]),"fine vectors",len(B[s]),
          "labeled pairs still uncovered after each t",missed.tolist(),
          "examples",examples,flush=True)
print("t order:",ts)
print("Unrestricted q=9 candidates lacking a certificate:",total_left,"of",5972330545875)
```
