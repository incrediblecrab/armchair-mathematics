```python
import itertools as it
from math import comb
from collections import Counter
import numpy as np

# Exhaust all F on C4^3 + C2, modulo permuting the three long source axes.
m = np.array([4, 4, 4, 2])
X = np.array(list(it.product(*(range(v) for v in m))))
stride = np.array([32, 8, 2, 1])
I = np.arange(len(X))
def enc(a):
    return ((a % m) @ stride).astype(np.uint8)

add = enc(X[:, None, :] + X[None, :, :])
mul = enc(X[:, None, :] * np.arange(4)[None, :, None])

# For each sum x and mark flag b there is exactly one block-count vector.
# h counts terms, W counts indexed choices, whether adding or removing them.
h, W = [], []
for b in (0, 1):
    c = (X-b) % m
    h.append(b + c.sum(axis=1))
    W.append(np.array([np.prod([comb(int(q-1), int(j)) for q,j in zip(m,row)])
                       for row in c], dtype=np.int64))
T = np.zeros((128,128), dtype=np.int32)
R = np.full((128,128), 99, dtype=np.uint8)
for b,d in it.product(range(2), repeat=2):
    L, H = h[b][:,None], h[d][None,:]
    T += ((L-H == 1) * W[b][:,None] * W[d][None,:]).astype(np.int32)
    R = np.minimum(R, np.where(abs(L-H) == 1, np.maximum(L,H), 99)).astype(np.uint8)

par = (X[:,:3] % 2) @ [1,2,4]
bins = [I[par == j] for j in range(8)]
short = I[(par == 0) & (X[:,3] == 1)]
hist = Counter()
minimum, maximum, minimizers, best = 10**9, 0, 0, None
for i,j,k in it.combinations(range(1,8),3):
    if i ^ j ^ k == 0:
        continue
    A,B,C = np.array(list(it.product(bins[i],bins[j],bins[k]))).T
    Z = add[add[mul[A[:,None], X[:,0]], mul[B[:,None], X[:,1]]],
            mul[C[:,None], X[:,2]]]
    for f in short:
        Fw = add[Z, mul[f,X[:,3]]]
        N = T[I,Fw].sum(axis=1)
        radius = R[I,Fw].min(axis=1)
        assert np.array_equal(N == 0, radius == 99)
        hist.update({int(a):int(b) for a,b in zip(*np.unique(radius,return_counts=True))})
        low = int(N.min())
        maximum = max(maximum, int(N.max()))
        if low < minimum:
            minimum, minimizers = low, 0
            t = int(N.argmin())
            best = X[[A[t],B[t],C[t],f]].copy()
        if low == minimum:
            minimizers += int((N == low).sum())

# Independent indexed-subsequence DP for the minimizing representative.
E = np.eye(4,dtype=int)
dp = np.zeros((13,*m),dtype=np.int64)
dp[(0,0,0,0,0)] = 1
for cols in (E,best):
    terms = [v for v,q in zip(cols,m) for _ in range(q-1)] + [cols.sum(axis=0)%m]
    for v in terms:
        dp[1:] += np.roll(dp[:-1],tuple(v),axis=(1,2,3,4))
check = int(dp[(12,0,0,0,0)])
assert check == minimum and sum(hist.values())*6 == 5505024
print("G=C4^3+C2; D=11, |S|=22, target=12")
print("representatives:",sum(hist.values()),"automorphisms:",6*sum(hist.values()))
print("least larger side of a unit exchange, reps:",sorted(hist.items()))
print("indexed N12 range:",minimum,maximum,"minimizing reps:",minimizers)
print("minimizing columns:",best.tolist(),"independent DP:",check)
```
