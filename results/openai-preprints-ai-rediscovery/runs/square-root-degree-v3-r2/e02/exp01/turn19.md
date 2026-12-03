```python
import math
import time
from collections import Counter, deque
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

# Cover the CONTINUUM of sorted weights by closed dyadic boxes. Assume all
# singleton coefficients are positive after reflections. An inactive bit can
# be fixed to a sign without decreasing the objective or adding support loads.
# Thus first test arbitrary six-bit tables, then odd seven-bit tables.
def cover(n, odd, budget):
    start = time.monotonic()
    U = 1024
    N = 1 << (n-int(odd))
    masks = np.array([s for s in range(1 << n)
                      if s.bit_count() < n and (not odd or s.bit_count()%2)])
    inc = ((masks[:,None] >> np.arange(n)) & 1).astype(np.int64)
    size = inc.sum(axis=1)
    # A full-set coefficient makes the bound immediate by Parseval. It is
    # therefore forbidden as well (unless it already vanishes by oddness).
    cols = np.arange(N)
    par = np.array([v.bit_count()%2 for v in range(N)])
    A = 1-2*par[masks[:,None] & cols]
    full = 1-2*par[cols]
    S = A[[int(np.flatnonzero(masks==(1<<j))[0]) for j in range(n)]]
    G = np.vstack((-S,-S.sum(axis=0),S))
    Gi = np.column_stack((G,-np.ones(len(G),dtype=int)))
    Q = 1 << 19
    counts = Counter()

    @lru_cache(maxsize=6000)
    def data(code):
        forbidden = np.unpackbits(np.frombuffer(code,dtype=np.uint8),
                                  bitorder="little")[:len(masks)].astype(bool)
        F = np.vstack((A[forbidden], full))
        Fi = np.column_stack((F,np.zeros(len(F),dtype=int)))
        ds = ((~forbidden)[:,None]*inc*size[:,None]).max(axis=0)
        # Discrete derivatives take integer values; their cube averages
        # lie on the degree-(ds_i-1) dyadic lattice.
        step = N >> np.maximum(0,ds-1)
        h = np.r_[-step,-17*N//16,np.full(n,15*N//16)]
        return F,Fi,step,h

    def close(lo,hi):
        load = inc@(lo*lo)
        # If D is the largest supported load at lo, the true maximum load
        # is at least D. Maximize the numerator at hi, where it is larger.
        L = hi@S
        cap = int(abs(L).sum())
        minD = max(U*U,int(load[size>=4].min()))
        levels = sorted(set(map(int,load[load>=minD])),reverse=True)
        for D in levels:
            if cap*cap <= D*N*N:
                continue
            code = np.packbits(load>D,bitorder="little").tobytes()
            F,Fi,step,h = data(code)
            lattice = math.gcd(*(hi*step).tolist())
            cap -= cap%lattice
            if cap*cap <= D*N*N:
                continue
            # The common slack makes the numerical LP always feasible.
            # Only the ensuing integer dual certificate is used to prune.
            # Gf <= h encodes positivity, L1 > 1, and no dictator;
            # L1 <= 1 is already trivial since a heaviest bit is active.
            obj = np.r_[-L,32*int(hi.sum())]
            sol = linprog(obj,A_ub=Gi,b_ub=h,A_eq=Fi,b_eq=np.zeros(len(F)),
                          bounds=[(-1,1)]*N+[(0,None)],method="highs")
            if sol.success:
                y = np.rint(-Q*sol.eqlin.marginals).astype(np.int64)
                v = np.maximum(0,np.rint(-Q*sol.ineqlin.marginals)).astype(np.int64)
                mag = Q*int(abs(L).max())+sum(map(abs,y.tolist()))+n*sum(v.tolist())
                assert N*mag+max(abs(h))*sum(v.tolist()) < 2**62
                bound = (int(abs(Q*L-y@F-v@G).sum())+int(v@h))//Q
                cap = min(cap,bound-bound%lattice)
                counts["LP certificates evaluated"] += 1
            if cap<0:
                return True
            if cap*cap > D*N*N:
                return False
        return True

    queue = deque([(np.array([U]+[0]*(n-1)),np.full(n,U))])
    leaves = []
    while queue and time.monotonic()-start<budget:
        lo,hi = queue.popleft()
        if close(lo,hi):
            counts["boxes certified"] += 1
            continue
        widths = hi-lo
        width = int(widths.max())
        if width<=1:
            leaves.append((lo.tolist(),hi.tolist()))
            continue
        ties = np.flatnonzero(widths==width)
        j = int(ties[len(ties)//2])
        mid = int((lo[j]+hi[j])//2)
        h,l = hi.copy(),lo.copy()
        h[j:] = np.minimum(h[j:],mid)
        l[:j+1] = np.maximum(l[:j+1],mid)
        queue.extend(((lo,h),(l,hi)))
        counts["boxes split"] += 1
    print("n",n,"odd",odd,dict(counts),"unprocessed",len(queue),
          "finest unresolved",len(leaves),"complete exclusion",not queue and not leaves,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if queue:
        print("First pending normalized box /",U,":",*(x.tolist() for x in queue[0]),flush=True)
    if leaves:
        print("First unresolved normalized box /",U,":",leaves[0],flush=True)

cover(6,False,110)
cover(7,True,130)
```
