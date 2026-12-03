```python
import itertools as it
from functools import lru_cache
from collections import Counter
import numpy as np

# Rebuild from scratch; no paths or variables from earlier runs are used.
M = np.arange(65536, dtype=np.int32)
pop = np.array([x.bit_count() for x in range(65536)], dtype=np.uint8)
add = np.array([[(x+y)%4 + 4*((x//4+y//4)%4) for y in range(16)]
                for x in range(16)], dtype=np.uint16)
T = np.zeros((16,65536),dtype=np.uint16)
S = np.zeros((65536,17),dtype=np.uint16)
S[:,0] = 1
for b in range(16):
    p = 1 << b
    T[:,p:2*p] = T[:,:p] | (np.uint16(1) << add[:,b:b+1])
for b in range(16):
    p = 1 << b
    S[p:2*p,1:] = S[:p,1:] | T[b,S[:p,:-1]]
Hs = [(0,), (0,2), (0,1,2,3), (0,2,8,10), (0,1,2,3,8,9,10,11)]
Q = np.array([16//len(h) for h in Hs])
cos = [sorted({sum(1<<int(add[a,h]) for h in H) for a in range(16)}) for H in Hs]
proj = np.array([sum(((M&c)!=0).astype(np.int16) for c in cs) for cs in cos])
cost = np.zeros((17,17,5),dtype=np.int16)
zall = np.zeros((17,17),dtype=bool)
for s in range(17):
    I = M[pop==s]
    for j in range(s+1):
        col = S[I,j]
        cost[s,j] = proj[:,col].min(axis=1)-1
        zall[s,j] = np.all(col&1)
maps = [tuple((a*(i%3)+b*(i//3)+u)%3 + 3*((c*(i%3)+d*(i//3)+v)%3)
              for i in range(9))
        for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3
        for u,v in it.product(range(3),repeat=2)]
P = np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p = 1<<i
    P[:,p:2*p] = P[:,:p] | np.array([1<<f[i] for f in maps],dtype=np.int16)[:,None]
bits = [tuple(i for i in range(9) if x>>i&1) for x in range(512)]
@lru_cache(None)
def orientations(groups):
    ans = []
    def visit(k,free,stab,seq):
        if k==len(groups):
            ans.append(seq)
            return
        seen = set()
        for I in it.combinations(bits[free],groups[k]):
            h = sum(1<<i for i in I)
            if h not in seen:
                orbit = P[stab,h]
                seen.update(orbit.tolist())
                visit(k+1,free^h,stab[orbit==h],seq+I)
    visit(0,511,np.arange(432),())
    return np.array(ans,dtype=np.int16)
def parts(left,top,slots):
    if not left:
        yield ()
    elif slots:
        for k in range(min(left,top),(left+slots-1)//slots-1,-1):
            for tail in parts(left-k,k,slots-1):
                yield (k,)+tail
@lru_cache(None)
def compositions(m):
    return np.array([tuple(b-a-1 for a,b in zip((-1,)+cuts,cuts+(12+m-1,)))
                     for cuts in it.combinations(range(12+m-1),m-1)],dtype=np.int16)

def match(rows,J,ordered):
    """First admissible pattern in the supplied order, one per outer profile."""
    ans = np.full(len(rows),-1,dtype=int)
    if not len(ordered):
        return ans
    # The outer tests depend only on the residues, so keep the first occurrence.
    code = (J[ordered]%3) @ (3**np.arange(J.shape[1],dtype=np.int32))
    _,first = np.unique(code,return_index=True)
    order = ordered[np.sort(first)]
    for h in range(0,len(order),128):
        I = np.flatnonzero(ans<0)
        if not len(I):
            break
        ix = order[h:h+128]
        Z = J[ix].T
        ok = ((rows[I]%3 @ Z)%3==0)&((rows[I]//3 @ Z)%3==0)
        sel = np.flatnonzero(ok.any(axis=1))
        ans[I[sel]] = ix[ok[sel].argmax(axis=1)]
    return ans

stats = Counter()
exceptions = Counter()
residue_types = Counter()
allpure_cases = Counter()
examples = {}
for s in parts(25,16,9):
    m = len(s)
    groups = tuple(len(list(g)) for _,g in it.groupby(s))
    rows = orientations(groups)
    stats[m,"total"] += len(rows)
    if any(zall[k,12] for k in s):
        continue
    L = np.array(s,dtype=np.int16)
    J = compositions(m)
    J = J[np.all(J<=L,axis=1)]
    C = sum(cost[k,J[:,i]] for i,k in enumerate(s))
    possible = C < Q-1
    fixed = np.all((J%4==0)&zall[L[None,:],J],axis=1)
    dead = match(rows,J,np.flatnonzero(~possible.any(axis=1)|fixed))>=0
    rows = rows[~dead]
    if not len(rows):
        continue
    stats[m,"residual"] += len(rows)
    active = (J>0)&(J<L)
    weights = np.prod(np.where(active,2,1+L),axis=1,dtype=np.int64)
    ix = np.flatnonzero(~possible[:,:4].any(axis=1))
    ix = ix[np.argsort(weights[ix],kind="stable")]
    chosen = match(rows,J,ix)
    for r,h in zip(rows,chosen):
        if h<0:
            stats[m,"no anchor"] += 1
            continue
        stats[m,"anchor"] += 1
        stats[m,"splits"] += int(weights[h])//2
        inactive = tuple(k for k,a in zip(s,active[h]) if k>1 and not a)
        exceptions[inactive] += 1
        if not inactive:
            allpure_cases[m] += 1
        examples.setdefault(("anchor",m),(s,r.tolist(),J[h].tolist()))
    rem = rows[chosen<0]
    if not len(rem):
        continue
    # For the remainder, find the smallest possible upper bound on
    # the index of the stabilizer of a proper sumset for one pattern.
    mx = np.max(np.where(possible,Q,0),axis=1)
    ix = np.lexsort((weights,mx))
    ch = match(rem,J,ix)
    assert np.all(ch>=0)
    for r,h in zip(rem,ch):
        residue_types[m,int(mx[h])] += 1
        examples.setdefault(("unanchored",int(mx[h])),(s,r.tolist(),J[h].tolist()))
assert sum(stats[m,"total"] for m in range(2,10))==33928
assert sum(stats[m,"residual"] for m in range(2,10))==18449
print("support: residual, index-2 anchor, no index-2 anchor, anchored binary profiles up to simultaneous flip, all nonsingletons forced pure")
for m in range(4,10):
    print(m,[stats[m,k] for k in ("residual","anchor","no anchor","splits")]+[allpure_cases[m]])
print("unforced nonsingleton sizes, frequencies:",exceptions.most_common(45))
print("unanchored (support, best max-index) counts:",sorted(residue_types.items()))
print("examples:",examples)
```
