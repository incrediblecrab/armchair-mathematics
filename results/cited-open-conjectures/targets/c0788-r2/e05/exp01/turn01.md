```python
import itertools as it
import math
import os
import tempfile
import numpy as np

work = tempfile.mkdtemp(prefix="harborth12_")
print("Work directory:", work, flush=True)

# Translate the heavier parity class to the even heights. It is unique
# because 25 is odd. The residual affine group has 24 elements.
actions = [(u,b) for u in (1,5,7,11) for b in range(6)]
even = np.array([[(u*i+b)%6 for i in range(6)] for u,b in actions])
odd = np.array([[(u*i+b+(u-1)//2)%6 for i in range(6)] for u,b in actions])
powers = 16**np.arange(5,-1,-1,dtype=np.int32)
triples = np.array(list(it.product(range(13), repeat=3)), dtype=np.int16)
by_sum = [triples[triples.sum(axis=1)==s] for s in range(26)]

def halves(s):
    parts = []
    for j in range(s+1):
        a,b = by_sum[j],by_sum[s-j]
        if len(a) and len(b):
            parts.append(np.column_stack((np.repeat(a,len(b),axis=0),
                                          np.tile(b,(len(a),1)))))
    return np.concatenate(parts)

def subset_dp(rows):
    # Index i denotes base height i in C6. The actual heights will be
    # 2*i on side A and 2*i+1 on side B.
    d = np.zeros((len(rows),13,6),dtype=np.int32)
    d[:,0,0] = 1
    for i in range(6):
        for j in range(int(rows[:,i].max())):
            d[:,1:] += np.roll(d[:,:-1],i,axis=2)*(rows[:,i]>j)[:,None,None]
    return d

def weight(s):
    return (12*(s%4==0)-3*(s%2==0)-1)*(4*(s%3==0)-1)

w = np.array([[[weight(2*(i+j)+l) for j in range(6)]
                for i in range(6)] for l in range(13)],dtype=np.int32)

def direct(profile):
    d = [[0]*12 for _ in range(13)]
    d[0][0] = 1
    for h,c in enumerate(profile):
        for _ in range(c):
            for k in range(12,0,-1):
                for r in range(12):
                    d[k][(r+h)%12] += d[k-1][r]
    assert sum(d[12]) == math.comb(25,12)
    return sum(v*weight(r) for r,v in enumerate(d[12]))

total = neg = zero = labelled = 0
least = 10**12
least_profile = None
for H in range(13,26):
    A,B = halves(H),halves(25-H)
    code = A@powers
    canonical = np.ones(len(A),dtype=bool)
    for p in {tuple(p) for p in even}:
        canonical &= code >= A[:,p]@powers
    A,code = A[canonical],code[canonical]
    stab = np.zeros(len(A),dtype=np.uint32)
    for i,p in enumerate(even):
        stab |= (code == A[:,p]@powers).astype(np.uint32)<<i
    wa = np.einsum("alh,lhj->alj",subset_dp(A)[:,::-1,:],w).reshape(-1,78)
    db = subset_dp(B).reshape(-1,78)
    bc = B@powers
    wins = [bc >= B[:,p]@powers for p in odd]
    for mask in np.unique(stab):
        ix = np.flatnonzero(stab==mask)
        perms = [i for i in range(24) if int(mask)>>i&1]
        iy = np.flatnonzero(np.logical_and.reduce([wins[i] for i in perms]))
        # Every partial integer dot product is bounded in absolute value
        # by 24*binom(25,12), so int32 suffices.
        scores = wa[ix] @ np.ascontiguousarray(db[iy].T)
        a,b = A[ix].astype(np.uint8), B[iy].astype(np.uint8)
        profile = np.empty(12,dtype=np.uint8)
        t,v = np.unravel_index(scores.argmin(),scores.shape)
        profile[::2],profile[1::2] = a[t],b[v]
        m = int(scores[t,v])
        assert direct(profile.tolist()) == m
        if m < least:
            least,least_profile = m,profile.tolist()
        total += scores.size
        neg += int(np.count_nonzero(scores<0))
        zero += int(np.count_nonzero(scores==0))
        labelled += len(ix)*(48//len(perms))*len(B)
        np.savez(os.path.join(work,f"h{H}_{int(mask)}.npz"),a=a,b=b,s=scores)
    print("heavy total",H,"cumulative classes / negative / zero:",
          total,neg,zero,flush=True)

expected = math.comb(36,11)-12*math.comb(23,11)
assert expected == labelled
print("Labelled:",labelled,"affine classes:",total,"negative:",neg,
      "zero:",zero,"minimum:",least,"minimizing profile:",least_profile)
```
