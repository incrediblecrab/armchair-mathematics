```python
from math import comb
from pathlib import Path
from time import monotonic
import gzip
import pickle
import numpy as np

root = Path("/home/runner/work/_temp/w/whittaker20-zk70mzp3")
start = monotonic()
totals = np.zeros(8, dtype=np.int64)
# pairs, finite k's, positive finite coefficients, finite internal zeros,
# positive/zero/negative Newton differences, Newton-inconclusive pairs

def check_pair(rho, sig, a):
    n = sum(rho)
    N, M = (z-1 for z in a.shape)
    assert N == sig[1] + 2*sig[2]
    offset = sum(comb(z, 2) for z in rho)
    B = a.astype(object)
    m = n
    while m and np.all(B.sum(axis=1) == 0):
        B = B.cumsum(axis=1)[:, :-1]
        m -= 1
    # A/(1-t)^n = B/(1-t)^m; keep the ORIGINAL chamber cutoff M.
    assert M >= m
    T = B.shape[1]-1
    i, j = np.nonzero(B)
    weights = B[i,j]
    l1 = sum(map(abs, weights))
    small = weights.astype(np.int64) if l1 < 2**62 else None
    r = max(1, m)  # chamber polynomial degree <= r-1
    stats = np.array([1,M,0,0,0,0,0,0], dtype=np.int64)

    def evaluate(k):
        L = N*k+T+1
        fits = small is not None and (
            m <= 1 or l1 * comb(L+m-2, m-1) < 2**62)
        f = np.zeros(L, dtype=np.int64 if fits else object)
        np.add.at(f, k*i+j, small if fits else weights)
        for _ in range(m):
            np.cumsum(f, out=f)
        D = N*k+offset
        assert L >= D+m+1 and f[D] == 1 and not f[D+1:].any(), (
            "degree or divisibility", rho, sig, k)
        c = f[:D+1]
        if np.any(c < 0):
            d = int(np.flatnonzero(c < 0)[0])
            print("ACTUAL CANDIDATE rho,sigma,k,d,value:",
                  rho, sig, k, d, int(c[d]), flush=True)
            raise SystemExit
        return c

    for k in range(1, M+1):
        c = evaluate(k)
        nz = np.flatnonzero(c)
        stats[2] += len(nz)
        stats[3] += len(c)-int(nz[0])-len(nz)
        if (rho,sig,k) == ((13,7,0),(9,7,4),2):
            print("degree-20 example rho,sigma,k,M,m,support,midpoint coefficient,sum:",
                  rho,sig,k,M,m,(int(nz[0]),len(c)-1),
                  (70,int(c[70])),int(sum(map(int,c))),flush=True)

    F = np.empty((r,N+1,M), dtype=object)
    G = np.zeros((r,r,N+1), dtype=object)
    for z in range(r):
        k = M+1+z
        c = evaluate(k)
        pad = np.zeros((N+1)*k, dtype=object)
        pad[:len(c)] = c
        blocks = pad.reshape(N+1,k)
        F[z] = blocks[:,:M]
        for x in range(z+1):
            G[x,z-x] = blocks[:,M+x]

    def count(v, label):
        pos = np.count_nonzero(v > 0)
        neg = np.count_nonzero(v < 0)
        stats[4:7] += (pos, v.size-pos-neg, neg)
        if neg and not stats[7]:
            idx = tuple(map(int,np.argwhere(v < 0)[0]))
            print("Inconclusive Newton difference (not a counterexample):",
                  rho,sig,M,label,idx,int(v[idx]),flush=True)
            stats[7] = 1

    # For 0 <= s < M, vary k=M+1+x at fixed d=hk+s.
    for order in range(r):
        count(F[0], ("fixed s",order))
        F = F[1:]-F[:-1]

    # For s >= M, put s=M+x, k=M+1+x+y.
    for dy in range(r):
        col = G[:r-dy,0,:]
        for dx in range(r-dy):
            count(col[0], ("free s",dx,dy))
            col = col[1:]-col[:-1]
        G = G[:,1:,:]-G[:,:-1,:]
    return stats

for n in range(1,21):
    with gzip.open(root / f"degree{n:02}.pkl.gz","rb") as fd:
        level = pickle.load(fd)
    stats = np.zeros_like(totals)
    for (rho,sig),a in level.items():
        stats += check_pair(rho,sig,a)
    totals += stats
    print("degree",n,"counts",stats.tolist(),"elapsed",
          round(monotonic()-start,1),flush=True)
print("TOTAL",totals.tolist(),flush=True)
```
