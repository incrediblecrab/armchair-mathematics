```python
from itertools import permutations, product
from time import monotonic
import numpy as np

# Exhaust unrestricted rank-five bases, pruning as soon as any subset
# of columns already gives a certificate independent of h.
def scan(q, p, seconds):
    r = 5
    H = r*(q-1)
    targets = (H, H-3, H+2, 5*q)
    pw = q**np.arange(4, -1, -1, dtype=np.int64)
    pp = p**np.arange(4, -1, -1, dtype=np.int64)
    V = (np.arange(q**5)[:,None] // pw) % q
    modp = (V % p) @ pp
    perm = np.array([V[:,s] @ pw for s in permutations(range(5))])
    s0 = ((-V) % q).sum(axis=1)
    s1 = 1 + ((-1-V) % q).sum(axis=1)
    good = np.array([np.isin(s+s0, targets) | np.isin(s+s1, targets)
                     for s in range(H+1)])
    end = monotonic() + seconds
    parents, prev = [()], {()}
    singles = np.flatnonzero(modp != 0).tolist()
    for d in range(1,6):
        labelled, reps = set(), []
        for P in parents:
            if monotonic() > end:
                print("q",q,"stopped during depth",d,"completed depths only",flush=True)
                return
            if P:
                A = V[list(P)]
                span = {int(((np.array(t) @ A % p) @ pp))
                        for t in product(range(p),repeat=len(P))}
                facets = [P[:i]+P[i+1:] for i in range(len(P))]
                cand = [g for g in singles if g>P[-1] and modp[g] not in span
                        and (d==2 or all(f+(g,) in prev for f in facets))]
            else:
                A = np.empty((0,5),dtype=np.int64)
                cand = singles
            G = np.array(cand, dtype=np.int64)
            # All proper subsets have already failed. Only test y with full
            # support on this d-set. A mark of the standard basis is optional.
            for t in product(range(1,q),repeat=d-1):
                if not G.size:
                    break
                off = np.asarray(t,dtype=np.int64) @ A
                for m in range(1,q):
                    ids = ((off + m*V[G]) % q) @ pw
                    G = G[~good[sum(t)+m,ids]]
                    if not G.size:
                        break
            for g in G.tolist():
                W = P+(g,)
                if W in labelled:
                    continue
                orbit = {tuple(v) for v in np.sort(perm[:,list(W)],axis=1).tolist()}
                labelled.update(orbit)
                reps.append(min(orbit))
        print("q",q,"d",d,"independent unordered column sets without witness:",
              len(labelled),"orbits:",len(reps),
              "example columns:",V[list(reps[0])].tolist() if reps else None,
              flush=True)
        if not reps:
            return
        if d==1:
            singles = sorted(w[0] for w in labelled)
        parents, prev = reps, labelled

for q,p in ((3,3),(4,2),(5,5)):
    scan(q,p,85)
```
