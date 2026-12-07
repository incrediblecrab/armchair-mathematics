```python
from itertools import combinations,permutations,product
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog

E,H,R=2047,47,7
def pts(m): return [j for j in range(11) if m>>j&1]
def sub(m,k): return [sum(1<<i for i in u) for u in combinations(pts(m),k)]
old=sorted({((h<<i)|(h>>(11-i)))&E for h in (47,115,155,213,233,331) for i in range(11)})
K=sorted(set(old)-{H}|set(sub(H,4)))
T=sorted(sub(E,3)); outside=sorted(set(T)-set(sub(H,3)))
A,B,C=map(pts,(R,H^R,E^H))
grp=[]
for a,b,c in product(permutations(A),permutations(B),permutations(C)):
    p=dict(zip(A+B+C,a+b+c))
    def im(m): return sum(1<<p[j] for j in pts(m))
    if all(im(h) in old for h in old): grp.append({m:im(m) for m in K+T})
def canonical(S): return min(tuple(sorted(p[m] for m in S)) for p in grp)

# Finish the full stabilizer-invariant slice using the certified integer caps
# from turn 2. A negative contribution from an outside height-3 triple costs
# at most a-4, since all four containing pentads must have height >=3.
caps=[
[0,1,1,0,1,3,1,0,1,0,1],[1,1,2,1,2,3,2,1,1,1,2],
[1,2,2,1,3,3,2,1,2,2,3],[2,2,2,2,4,4,2,2,3,2,4],
[2,3,3,2,4,4,3,2,3,3,4],[3,3,3,3,5,4,3,3,4,3,5],
[3,4,3,3,5,5,3,3,4,3,5],[4,4,4,4,6,5,4,4,4,4,6]]
sizes=[12,6,6,6,2,3,3,12,6,6,3]
for a,cap,n3 in zip(range(5,13),caps,[0,0,0,0,0,2,2,8]):
    loss=sum(n*(comb(k,4)-(k-3 if i==5 else 0)) for i,(n,k) in enumerate(zip(sizes,cap)))
    print("invariant a, rigorous Q lower bound:",a,comb(a-1,4)+4-a-loss-(a-4)*n3)

# Asymmetric search at a=7. Test *necessary* constraints on supersets of a
# specified heavy support. Propagate only rigorous integer lower bounds.
a=7
tidx={u:i for i,u in enumerate(T)}
hidx={h:i for i,h in enumerate(K)}
inc=np.array([[h&u==u for h in K] for u in T],dtype=np.int64)
deg=inc.sum(axis=1)
fixed=np.array([4 if h&R==R else 0 for h in K])
hc=np.array([fixed[i] if h&H==h else a-2 if h&R==R else a-4 for i,h in enumerate(K)])
tc=np.array([0 if u&H==u and u!=R else 3 for u in T])
initial=np.array([fixed[i] if h&H==h else 3 if h&R==R else 0 for i,h in enumerate(K)])
# Within a pentad, two distinct triples demand their sum over their meet.
# Families through a common pair give possibly stronger disjoint demands.
loc=[]
for h in K:
    ids=[tidx[u] for u in sub(h,3)]
    loc.append((ids,[[tidx[u] for u in sub(h,3) if u&p==p] for p in sub(h,2)]))
anchors=[]
fl=T+K
for P in [0]+sub(E,1)+sub(E,2):
    ids=[i for i,m in enumerate(fl) if P&m==P]
    mat=np.array([[int(m>>j&1) for j in pts(E^P)] for m in (fl[i] for i in ids)],dtype=np.int64)
    anchors.append((np.array(ids),mat))
kills=Counter()
@lru_cache(None)
def survives(S):
    t=np.array([3 if u in S or u==R else 0 for u in T])
    h=initial.copy()
    while True:
        hh=np.array([max(h[i],sum(sorted(t[ids])[-2:]),max(sum(t[v]) for v in sets))
                     for i,(ids,sets) in enumerate(loc)])
        if np.any(hh>hc): kills["inside hyperplane"]+=1; return False
        tt=np.maximum(t,(inc@hh-a+deg-2)//(deg-1))
        if np.any(tt>tc): kills["triple-to-top"]+=1; return False
        if np.array_equal(hh,h) and np.array_equal(tt,t): break
        h,t=hh,tt
    z=np.r_[t,h]
    # On [P,E], P rank <=2, every singleton has nonnegative mass
    # (individual singleton extensions are flats of height >=0).
    for ids,mat in anchors:
        zz=z[ids]; pos=zz>0; zz=zz[pos]; M=mat[pos]
        if not len(zz): continue
        sol=linprog(-zz,A_ub=M.T,b_ub=np.ones(M.shape[1]),bounds=(0,None),method="highs")
        assert sol.success
        if -sol.fun>a+1e-8:
            w=np.maximum(0,np.rint(25200*sol.x)).astype(np.int64)
            if int(zz@w)>a*int((M.T@w).max()):
                kills["exact weighted top packing"]+=1
                return False
    return True

# Search up to four outside heavy triples, extending only surviving orbits.
# The old numerical filter is unnecessary for exclusions: Q<0 implies it
# whenever V>0, by the exactly checked jumps.
level={()}
for k in range(1,5):
    cand={canonical(S+(u,)) for S in level for u in outside if u not in S}
    level={S for S in sorted(cand) if survives(S)}
    print("a=7 outside-heavy count / tested orbits / surviving orbits / labelled survivors",
          k,len(cand),len(level),sum(len({tuple(sorted(p[m] for m in S)) for p in grp}) for S in level),
          "sample",min(level,default=None),"cumulative cuts",dict(kills),flush=True)
    if not level: break
```
