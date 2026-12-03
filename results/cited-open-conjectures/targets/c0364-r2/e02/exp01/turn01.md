```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def screen(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [v for v in V if min(*v,n-sum(v)) > 0]
    k = len(I)
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    def step(v,t):
        a,b = D[t%6]
        return v[0]+a,v[1]+b
    R, edges = [], {}
    for v in V:
        for t in range(3):
            w,a,b = step(v,t),step(v,t-1),step(v,t+1)
            if w in V and a in V and b in V:
                edges[frozenset((v,w))] = len(R)
                R.append([int(x==v)+int(x==w)-int(x==a)-int(x==b) for x in I])
    A = np.array(R,dtype=int)
    assert len(R)==3*n*(n-1)//2
    around = [[edges[frozenset((v,step(v,t)))] for t in range(6)] for v in I]
    sym = [[I.index(tuple((i,j,n-i-j)[a] for a in perm[:2])) for i,j in I]
           for perm in permutations(range(3))]
    # All minors have absolute value <= 2^k < 65521 by Hadamard.
    @lru_cache(None)
    def full(rows):
        if len(rows)<k:
            return False
        basis = {}
        for r in rows:
            x = R[r][:]
            for j in range(k):
                h = x[j] % 65521
                if not h:
                    continue
                if j not in basis:
                    inv = pow(h,-1,65521)
                    basis[j] = [(u*inv)%65521 for u in x[j:]]
                    break
                for l,u in enumerate(basis[j],j):
                    x[l] -= h*u
            if len(basis)==k:
                return True
        return False

    seen = set()
    tally, lowerhist = Counter(), Counter()
    samples = {}
    for mask in range(1,1<<k):
        if mask in seen:
            continue
        orb = {sum(((mask>>j)&1)<<s[j] for j in range(k)) for s in sym}
        seen.update(orb)
        wgt = len(orb)
        p = np.array([(mask>>j)&1 for j in range(k)])
        odd = np.flatnonzero(p)
        lo0 = (A@p)%2
        if not full(tuple(np.flatnonzero(lo0==0))):
            continue
        tally["parity_masks_passing_rank"] += wgt
        oddsites = [g for g in around if lo0[g[0]] != lo0[g[3]]]
        # At a site, s0-s3 = s2-s5 = s4-s1 for its six cyclic edge slacks.
        # If odd, the three differences have a common strict sign.
        displacements = np.array(list(product((-1,1),repeat=len(odd))),dtype=int)
        delta = displacements @ A[:,odd].T
        for signs in product((0,1),repeat=len(oddsites)):
            tally["sign_patterns"] += wgt
            arcs = [(g[(t+3)%6],g[t]) for g,sg in zip(oddsites,signs)
                    for t in range(sg,6,2)]
            lo = lo0.copy()
            for _ in range(len(R)+1):
                changed = False
                for a,b in arcs:
                    if lo[b] < lo[a]+1:
                        lo[b] = lo[a]+1
                        changed = True
                if not changed:
                    break
            else:
                continue
            zeros = tuple(np.flatnonzero(lo==0))
            if not full(zeros):
                continue
            tally["sign_patterns_passing_rank"] += wgt
            # Each passing rounding gives a distinct integral hive at b
            # for EVERY doubled hive realizing this mask/sign pattern.
            guaranteed = int(np.all(delta+lo >= 0,axis=1).sum())
            lowerhist[guaranteed] += wgt
            if guaranteed not in samples:
                samples[guaranteed] = (mask,signs,len(zeros))
    print("rank",n,"interior order",I,flush=True)
    print("counts",dict(tally),"guaranteed roundings histogram",sorted(lowerhist.items()),flush=True)
    print("sample (mask, signs, number of potentially tight rhombi) by lower bound",
          sorted(samples.items())[:12],flush=True)

for n in (5,6):
    screen(n)
```
