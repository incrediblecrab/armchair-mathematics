```python
from itertools import product, permutations
from collections import Counter
import math
import numpy as np

b = 5
Y = np.array(list(product(range(3), repeat=b)), dtype=np.int16)
C = Y[Y.sum(axis=1) % 3 == 1]
pw = 3**np.arange(b-1, -1, -1)
ids = np.full(3**b, -1, dtype=np.int16)
ids[C @ pw] = np.arange(len(C))
perm = np.array([ids[C[:,p] @ pw] for p in permutations(range(b))], dtype=np.uint8)
negdot = ((-Y @ Y.T) % 3).astype(np.uint8)
Ly = Y.sum(axis=1).astype(np.uint8)
Wy = (Y == 1).sum(axis=1).astype(np.uint8)

def canonical(A):
    # Lexicographically smallest sorted column set among all row permutations.
    images = np.sort(perm[:, A], axis=2)
    s = np.zeros(images.shape[:2], dtype=np.uint64)
    t = np.zeros(len(A), dtype=np.uint64)
    for i in range(A.shape[1]):
        s = 128*s + images[:,:,i]
        t = 128*t + A[:,i]
    return np.all(s >= t, axis=0), np.sum(s == t, axis=0)

prefix = np.empty((1,0), dtype=np.uint8)
orbit_total = 0
hist = Counter()
best = None
witness = None
for d in range(1,b+1):
    nxt = []
    ncanon = 0
    for start in range(0,len(prefix),64):
        base = prefix[start:start+64]
        ii, jj = np.where(np.arange(len(C))[None,:] >
                          (base[:,-1:].astype(int) if d > 1 else np.full((len(base),1),-1)))
        A = np.column_stack((base[ii],jj)).astype(np.uint8)
        for pos in range(0,len(A),512):
            aa = A[pos:pos+512]
            keep, stab = canonical(aa)
            aa, stab = aa[keep], stab[keep]
            ncanon += len(aa)
            if not len(aa):
                continue
            if d < b:
                nxt.append(aa)
                continue
            rows = C[aa].transpose(0,2,1) @ pw
            X = negdot[rows]
            nonker = (X.sum(axis=1,dtype=np.uint8)[:,1:] != 0).all(axis=1)
            X, aa, stab = X[nonker], aa[nonker], stab[nonker]
            if not len(aa):
                continue
            orbit_total += int((120 // stab).sum())
            L = X.sum(axis=1,dtype=np.uint8) + Ly
            assert np.all(L % 3 == 0)
            W = np.left_shift(np.int64(1), (X==1).sum(axis=1) + Wy)
            P = np.stack([((L==3*j)*W).sum(axis=1) for j in range(7)],axis=1)
            for pp in P:
                hist[tuple(map(int,pp))] += 1
            q = int(P[:,4].argmin())
            if best is None or P[q,4] < best:
                best = int(P[q,4])
                witness = (C[aa[q]].T.tolist(),P[q].tolist())
    print("subset size, row-orbits before independence filter:",d,ncanon,flush=True)
    if d < b:
        prefix = np.concatenate(nxt)
expected = 81*math.prod(81-3**i for i in range(4))//math.factorial(5)
assert orbit_total == expected
print("independent row-orbits, expanded unordered bases, distinct P:",sum(hist.values()),orbit_total,len(hist))
print("missing degree 3, degree 4 respectively:",*[sum(v for p,v in hist.items() if not p[j]) for j in (3,4)])
print("target min, max:",best,max(p[4] for p in hist))
print("minimum matrix by rows and ordinary-term block P:",witness)

M = np.array(witness[0],dtype=int)
I = np.eye(b,dtype=int)
terms = [u for B in (I,M) for v in B.T for u in (v,v)] + [I.sum(axis=1)%3,M.sum(axis=1)%3]
dp = np.zeros((13,3**b),dtype=np.int64)
dp[0,0] = 1
for v in terms:
    source = ((Y-v)%3) @ pw
    dp[1:] += dp[:-1][:,source]
assert dp[12,0] == best
print("independent indexed DP on all 22 terms, N12:",int(dp[12,0]))
```
