```python
import itertools as it
import pickle
import tempfile
from functools import lru_cache
from pathlib import Path
from collections import Counter
import numpy as np

work = Path(tempfile.mkdtemp(prefix="harborth12_"))
F = 65535
M = np.arange(65536, dtype=np.int32)
pop = np.array([a.bit_count() for a in range(65536)], dtype=np.uint8)
add = np.array([[(x+y)%4 + 4*((x//4+y//4)%4) for y in range(16)]
                for x in range(16)], dtype=np.uint8)
T = np.zeros((16,65536), dtype=np.uint16)
for b in range(16):
    p = 1 << b
    T[:,p:2*p] = T[:,:p] | (np.uint16(1) << add[:,b:b+1].astype(np.uint16))
S = np.zeros((65536,17), dtype=np.uint16)
S[:,0] = 1
for b in range(16):
    p = 1 << b
    S[p:2*p,1:] = S[:p,1:] | T[b,S[:p,:-1]]
assert all(S[F,j] == F for j in range(1,16))
assert np.all(S[M,pop] != 0) and np.all(pop[S[M,pop]] == 1)

# One representative of each automorphism type of proper subgroup of C4^2.
Hs = [(0,), (0,2), (0,1,2,3), (0,2,8,10), tuple(range(4))+tuple(range(8,12))]
def cosets(H):
    return sorted({sum(1 << int(add[a,h]) for h in H) for a in range(16)})
Q = np.array([16//len(h) for h in Hs])
cos = [cosets(h) for h in Hs]
proj = np.array([sum(((M & c)!=0).astype(np.int16) for c in cs) for cs in cos])
cost = np.zeros((17,17,len(Hs)), dtype=np.int16)
zall = np.zeros((17,17), dtype=bool)
for s in range(17):
    I = M[pop == s]
    for j in range(s+1):
        col = S[I,j]
        cost[s,j] = proj[:,col].min(axis=1)-1
        zall[s,j] = np.all(col & 1)
canon = T.min(axis=0)
print("workspace",work,flush=True)
print("translation classes by size:", np.bincount(pop[M[canon==M]]).tolist())
print("sizes forcing a zero 12-sum in one fiber:", np.flatnonzero(zall[:,12]).tolist())
np.savez(work/"inner.npz",T=T,S=S,pop=pop,add=add,cost=cost,zall=zall,canon=canon)

# Affine-profile enumeration: stabilize each previously assigned equal-size block
# setwise; put the next block in each orbit of the remaining positions.
maps = []
for a,b,c,d in it.product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for u,v in it.product(range(3),repeat=2):
            maps.append(tuple((a*(i%3)+b*(i//3)+u)%3 +
                              3*((c*(i%3)+d*(i//3)+v)%3) for i in range(9)))
assert len(set(maps)) == 432
P = np.zeros((432,512),dtype=np.int16)
for i in range(9):
    p = 1 << i
    P[:,p:2*p] = P[:,:p] | np.array([1<<f[i] for f in maps],dtype=np.int16)[:,None]
bits = [tuple(i for i in range(9) if x>>i&1) for x in range(512)]
@lru_cache(None)
def orientations(blocksizes):
    ans = []
    def visit(k,free,stab,seq):
        if k == len(blocksizes):
            ans.append(seq)
            return
        seen = set()
        for I in it.combinations(bits[free],blocksizes[k]):
            h = sum(1<<i for i in I)
            if h in seen:
                continue
            orbit = P[stab,h]
            seen.update(orbit.tolist())
            visit(k+1,free^h,stab[orbit==h],seq+I)
    visit(0,511,np.arange(432),())
    return np.array(ans,dtype=np.int16)
def parts(left,top,slots):
    if not left:
        yield ()
    elif slots:
        for k in range(min(left,top), (left+slots-1)//slots-1, -1):
            for tail in parts(left-k,k,slots-1):
                yield (k,)+tail
@lru_cache(None)
def compositions(m):
    if m == 1:
        return np.array([[12]],dtype=np.int8)
    return np.array([tuple(b-a-1 for a,b in zip((-1,)+cuts,cuts+(12+m-1,)))
                     for cuts in it.combinations(range(12+m-1),m-1)],dtype=np.int8)

stats = Counter()
res = []
for s in parts(25,16,9):
    m = len(s)
    groups = tuple(len(list(g)) for _,g in it.groupby(s))
    labels = orientations(groups)
    stats[m,"total"] += len(labels)
    if any(zall[k,12] for k in s):
        stats[m,"single"] += len(labels)
        continue
    L = np.array(s)
    J = compositions(m)
    J = J[np.all(J<=L,axis=1)]
    full = np.all(sum(cost[k,J[:,i]] for i,k in enumerate(s)) >= Q-1,axis=1)
    fixed0 = np.all((J%4==0) & zall[L[None,:],J],axis=1)
    W = np.unique(J[full | fixed0]%3,axis=0).astype(np.int16)
    if len(W):
        ok = np.zeros(len(labels),dtype=bool)
        for start in range(0,len(W),128):
            I = np.flatnonzero(~ok)
            if not len(I):
                break
            Z = W[start:start+128]
            ok[I] = np.any(((labels[I]%3 @ Z.T)%3==0) &
                           ((labels[I]//3 @ Z.T)%3==0),axis=1)
    else:
        ok = np.zeros(len(labels),dtype=bool)
    stats[m,"pattern"] += int(ok.sum())
    for row in labels[~ok]:
        res.append((s,tuple(map(int,row))))
with open(work/"profiles.pkl","wb") as f:
    pickle.dump(res,f)
print("support: (affine profiles, single-fiber exclusions, universal pattern exclusions, remaining)")
for m in range(2,10):
    a,b,c = (stats[m,k] for k in ("total","single","pattern"))
    print(m,(a,b,c,a-b-c))
print("total residual",len(res),"by richest fiber",sorted(Counter(s[0] for s,_ in res).items()))

# Independent orbit-count check via fixed profiles (Burnside).
fix = 0
for f in maps:
    unseen = set(range(9))
    dp = [1]+[0]*25
    while unseen:
        x = next(iter(unseen))
        l = 0
        while x in unseen:
            unseen.remove(x)
            x=f[x]
            l+=1
        dp = [sum(dp[t-l*k] for k in range(min(16,t//l)+1)) for t in range(26)]
    fix += dp[25]
assert fix == 432*sum(stats[m,"total"] for m in range(2,10))
print("Burnside total",fix//432,flush=True)
```
