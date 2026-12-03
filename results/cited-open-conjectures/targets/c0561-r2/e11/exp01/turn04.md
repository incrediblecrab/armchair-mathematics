```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Size 109, t4>0, with at least one missing triple. Normalize a shattered
# unanchored K and its full/empty witnesses as in turn 1. No rank-support
# assumption. Turn 3 allows the cut |B intersect rank r|<=105 for r=4,5.
q, K, N = 109, 15, 511
A = np.arange(512, dtype=np.int16)
rk = np.array([a.bit_count() for a in range(512)])
le = (A[:,None] & A[None,:]) == A[:,None]
lt = le & ~np.eye(512,dtype=bool)
inc = ~(lt | lt.T)
roots = [(0,1,3,1),(1,0,2,2),(0,1,4,0),(1,0,3,1)]
weights = (0,224,189,144,84)
cutoff = 31752-252*q

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def split(cells,*masks):
    for m in masks:
        cells = [z for c in cells for z in (c&m,c&~m) if z]
    return cells

def sig(a,cells):
    return tuple((a&c).bit_count() for c in cells)

def isig(s,t,cells):
    return tuple(((s&c).bit_count(),(t&c).bit_count()) for c in cells)

def width(ids):
    if len(ids)<q:
        return len(ids)  # used only to reject in this case
    g = csr_matrix(lt[np.ix_(ids,ids)])
    return len(ids)-int(np.count_nonzero(maximum_bipartite_matching(
        g,perm_type="column")>=0))

def one(sizes):
    b,x,y,n = sizes
    U = K | (((1<<(b+x))-1)<<4)
    V = (((1<<b)-1)<<4) | (((1<<y)-1)<<(4+b+x))
    cells = split([511],K,U,V)
    ids = A[inc[U]&inc[V]&(A!=K)&(A!=(N^K))]
    reps = {}
    for s in range(512):
        if s.bit_count()==3:
            for t in subs(s):
                if (U&s)!=t and (V&s)!=t:
                    reps.setdefault(isig(s,t,cells),(s,t))

    stats = {j:Counter() for j in range(4)}
    ranges = {j:[] for j in range(4)}
    openreps = []
    calls = Counter()
    start = monotonic()
    for s,t in sorted(reps.values(),key=lambda z:(abs(z[1].bit_count()-1.5),z)):
        j = t.bit_count()
        stat = stats[j]
        stat["orbits"] += 1
        P = ids[(ids&s)!=t]
        w = width(P)
        if w<q or len(set((P&K).tolist()))<16:
            stat["width/K"] += 1
            continue
        cc = split(cells,s,t)
        # Exact support kernel: an element can occur in a q-antichain iff
        # deleting all its strict comparables leaves width >=q. The forced
        # U,V are isolated and can always be included.
        memo = {}
        keep = []
        for av in P:
            a = int(av)
            key = sig(a,cc)
            if key not in memo:
                memo[key] = width(P[inc[a,P]])>=q
                calls["support matchings"] += 1
            if memo[key]:
                keep.append(a)
        P = np.array(keep,dtype=np.int16)
        if len(set((P&K).tolist()))<16 or any(np.sum(rk[P]!=r)<4 for r in (4,5)):
            stat["kernel/K or dominant layer"] += 1
            continue
        # Separated upper bound on bonus: for each explicit mode solve
        # its cardinality-constrained member feasibility by exact width.
        # Also bound the support off each central layer in the mode branch.
        # Zero prices between the remaining probes keep this an upper bound.
        cache = {}
        def feasible(z,v,anchor):
            key = (anchor,isig(z,v,cc))
            if key not in cache:
                if anchor:
                    if U in (z,N^z) or V in (z,N^z):
                        cache[key] = False
                        return False
                    Q = P[(P!=z)&(P!=(N^z))]
                else:
                    if (U&z)==v or (V&z)==v or z==K:
                        cache[key] = False
                        return False
                    Q = P[(P&z)!=v]
                ans = (len(Q)>=q and all(np.sum(rk[Q]!=r)>=4 for r in (4,5))
                       and len(set((Q&K).tolist()))==16)
                if ans:
                    calls["mode matchings"] += 1
                    ans = width(Q)>=q
                cache[key] = ans
            return cache[key]
        ub = missing4 = 0
        for z in range(1,512):
            i = z.bit_count()
            if i>4:
                continue
            if any(feasible(z,v,False) for v in subs(z)):
                ub += weights[i]
                missing4 += i==4
            elif i==4 and feasible(z,0,True):
                ub += 42
        ranges[j].append((w,len(P),ub,missing4))
        if missing4<11 or ub<=cutoff:
            stat["separated bound"] += 1
        else:
            stat["open"] += 1
            openreps.append((s,t,w,len(P),ub,missing4))
    print("root",sizes,"seconds",round(monotonic()-start,1),"calls",dict(calls),
          "orbit counts by missing triple trace weight", {j:dict(c) for j,c in stats.items()},
          flush=True)
    for j,L in ranges.items():
        if L:
            print("  weight",j,"min/max [width,kernel size,bonus UB,possible missing 4]",
                  [(min(col),max(col)) for col in zip(*L)],flush=True)
    print("  surviving (S,T,width,kernel,bonus UB,possible missing 4):",
          sorted(openreps,key=lambda z:(z[3],z[4]))[:12],
          "of",len(openreps),flush=True)

for root in roots:
    one(root)
```
