```python
import itertools, math
from collections import Counter
import numpy as np

D, n, N = 16, 7, 128
I = np.arange(N)
bits = (I[:,None] >> np.arange(n)) & 1
X = 1 - 2*bits
wt = bits.sum(1)
W = 1 - 2*((bits @ bits.T) & 1)
ix = I[:,None] ^ I
kernels = np.stack([2**(n-wt)] +
                   [2**(n-(wt-bits[:,i]+wt%2)) for i in range(n)])
cap = np.sort(kernels[0])[::-1]
stats, examples = Counter(), {}
def record(key, ex=None):
    stats[key] += 1
    if ex is not None:
        examples.setdefault(key, ex)

# For any forbidden S, j disagreements require exactly
# (j +/- Walsh(g)(S)/2)/2 flips in the g*chi_S = +/-1 strata.
def stratify(a, g, w, F, budget, k):
    for s in sorted(F, key=lambda s:-abs(w[s])):
        plus = (g*W[s] == 1)
        p = np.r_[0,np.cumsum(np.sort(a[plus]))]
        m = np.r_[0,np.cumsum(np.sort(a[~plus]))]
        t = int(w[s])//2
        j = np.arange(abs(t), k+1, 2)
        jp, jm = (j+t)//2, (j-t)//2
        ok = (jp<len(p)) & (jm<len(m))
        j, jp, jm = j[ok], jp[ok], jm[ok]
        j = j[2*(p[jp]+m[jm]) < budget]
        if not len(j):
            return -1
        k = int(j[-1])
    return k

boxes = iter(itertools.combinations_with_replacement(range(1,D+1),n))
while True:
    batch = list(itertools.islice(boxes,1024))
    if not batch: break
    H = np.array(batch)
    M = H @ X.T
    A = np.abs(M)
    G = np.where(M>=0,1,-1)
    budgets = A.sum(1)-N*D
    F = ((H-1)**2) @ bits.T > D*D
    noncubic = (~F[:,wt>=4]).any(1)
    stats["Eabs"] += int(np.sum(budgets<=0))
    stats["cubic"] += int(np.sum((budgets>0)&~noncubic))
    rows = np.flatnonzero((budgets>0)&noncubic)
    if not len(rows): continue
    WW = G[rows] @ W
    VV = (WW*F[rows])**2
    K = (2*np.cumsum(np.sort(A[rows],axis=1),axis=1)<budgets[rows,None]).sum(1)
    U = np.sort(VV,axis=1)[:,::-1] @ cap
    for t,r in enumerate(rows):
        h = batch[r]
        v, w, k, upper = VV[t], WW[t], int(K[t]), int(U[t])
        forbidden = np.flatnonzero(F[r])
        if not len(forbidden):
            record("no forbidden S")
            continue
        if int(v.max())>4*k*k or int(v.sum())>4*N*k:
            record("single or Parseval")
            continue
        # First use the raw margin bound; then try a strengthened delta.
        q = None
        if upper**3 > k**4 << 41:
            vals = kernels @ v[ix]
            i,s = np.unravel_index(vals.argmax(),vals.shape)
            q = int(vals[i,s])
            if q**3 > k**4 << 41:
                record("raw BB only",(h,k,int(i),int(s),q))
                continue
        # For a probe of the more expensive stratified bound, use every
        # box where the rearrangement upper bound comes within a factor
        # of 16 of the needed Q^3, plus a deterministic 1-in-256 sample.
        near = 16*upper**3 > k**4 << 41
        sample = sum((i+3)**3*b for i,b in enumerate(h))%256==0
        if not (near or sample):
            record("not probed; raw BB impossible")
            continue
        k2 = stratify(A[r],G[r],w,forbidden,int(budgets[r]),k)
        if k2<0:
            record("stratified margin alone",(h,k))
        elif int(v.sum())>4*N*k2:
            record("stratified Parseval",(h,k,k2))
        elif upper**3 <= k2**4 << 41:
            record("even stratified BB impossible",(h,k,k2,upper))
        else:
            if q is None:
                vals = kernels @ v[ix]
                i,s = np.unravel_index(vals.argmax(),vals.shape)
                q = int(vals[i,s])
            if q**3 > k2**4 << 41:
                record("stratified BB only",(h,k,k2,int(i),int(s),q))
            else:
                record("try other bases",(h,k,k2,upper,q))
assert sum(stats.values())==math.comb(D+n-1,n)
for key,count in stats.items():
    print(key,count,examples.get(key))
```
