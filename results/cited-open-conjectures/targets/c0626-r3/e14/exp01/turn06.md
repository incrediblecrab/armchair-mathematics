```python
from collections import Counter
import numpy as np

# Recheck the carry certificates using block-by-block exact-length DP,
# then test every possible carry directly rather than adding hole sets.
reps6 = [
 (1,14,32,40),(1,14,32,48),(1,14,32,53),(1,14,32,242),
 (1,14,42,71),(1,14,66,114),(1,14,71,110),(1,14,110,151),
 (1,14,112,157),(1,14,112,159),(1,14,114,144),(1,40,94,231),
 (1,42,96,229),(1,42,96,599),(1,125,293,349),(14,32,38,40),
 (14,32,38,42),(14,32,42,53),(14,32,42,126),(14,32,42,166),
 (14,32,86,125),(14,32,86,724),(14,32,92,110),(14,32,92,149),
 (14,32,94,114),(14,40,96,131),(14,40,112,227),(14,40,112,229),
 (14,40,120,223),(14,66,112,174),(14,66,112,644),(14,66,174,498),
 (14,66,197,359),(14,112,274,698),(40,125,209,231)]
C = np.arange(59049)[:,None] // (3**np.arange(10)) % 3
B = C[C.sum(1)%3 == 0].astype(np.int16)
Bp = (-B)%3
h0 = (45-B.sum(1))//3
h1 = (45-Bp.sum(1))//3

for q,reps in [(5,[(14,32,42,53,71)]),(6,reps6)]:
    p = 3**np.arange(q-1)
    n = 3**(q-1)
    V = np.arange(n)[:,None] // p % 3
    diff = (((V[:,None]-V)%3)@p).astype(np.int16)
    neg = diff[0]
    exceptions = []
    min_wins, max_wins = [], []
    covered = 0
    for ci,ex in enumerate(reps):
        r = np.r_[3**np.arange(q),ex] % n
        R = V[r]
        s = (-B@R % 3)@p
        K = np.flatnonzero(s == 0)
        t = (-((B != 0)@R)%3)@p
        for short in range(10):
            # Leave out the marked block, add it back with capacity 2 or 1.
            A = np.zeros((16,n),bool)
            A[0,0] = True
            for i,ri in enumerate(r):
                if i != short:
                    for _ in range(2):
                        A[1:] |= A[:-1][:,diff[:,ri]]
            f1 = A.copy()
            f1[1:] |= A[:-1][:,diff[:,r[short]]]
            f0 = f1.copy()
            f0[1:] |= f1[:-1][:,diff[:,r[short]]]
            H = np.stack([f0,f1])
            def wins(inds,i,j):
                # For each possible first target x, the forced second
                # target is target_sum-x. At least one must be reachable.
                target_sum = t[inds] if i == 0 else diff[t[inds],s[inds]]
                first = H[(B[inds,short]==2).astype(int),h0[inds]-i]
                second = H[(Bp[inds,short]==2).astype(int),h1[inds]-j]
                return (first | np.take_along_axis(second,diff[target_sum],axis=1)).all(1)
            w = K[wins(K,0,0)]
            if q == 5:
                normal = np.arange(243)[:,None] // (3**np.arange(5)) % 3
                counts = (B[w,5:] @ normal.T % 3 == 0).sum(0)
                assert counts.min() > 0
                covered += len(counts)
                min_wins.append(int(counts.min()))
                max_wins.append(int(counts.max()))
            elif len(w):
                covered += 1
            else:
                exceptions.append((ci,short))
                inds = np.arange(len(B))
                ok = wins(inds,1,2)
                counts = np.bincount(s[ok],minlength=n)
                assert counts.min() > 0
                min_wins.append(int(counts.min()))
                max_wins.append(int(counts.max()))
    print("rank",q,"covered by core",covered,"core-only test exceptions",exceptions,
          "min/max oriented witnesses for normal or extra-sum cases",
          min(min_wins),max(max_wins),flush=True)
    if exceptions:
        print("exceptional frame extensions", {ci:reps[ci] for ci,_ in exceptions})
```
