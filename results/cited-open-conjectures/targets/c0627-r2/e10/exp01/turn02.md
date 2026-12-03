```python
from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import json
import numpy as np

P = Counter()
for c in combinations_with_replacement(range(9), 12):
    if sum(c) == 76 and c.count(0) <= 1:
        P[tuple(sum(x//3 == a for x in c) for a in (2,1,0))] += 1

@lru_cache(None)
def tables(h):
    pw = 3**np.arange(h, dtype=np.int32)
    d = (np.arange(3**h)[:,None] // pw % 3).astype(np.int16)
    add = np.zeros((3**h,3**h),dtype=np.int16)
    for j in range(h):
        add += (((d[:,j,None]+d[None,:,j])%3)*pw[j]).astype(np.int16)
    perms = list(permutations(range(h)))
    maps = np.array([d[:,p]@pw for p in perms],dtype=np.int16)
    wt = d.sum(axis=1).astype(np.int16)
    return d,wt,add,perms,maps,np.flatnonzero(wt%3==2)

base = (np.array([0],np.int16),np.array([0],np.int16))
def append(st,col,a,add):
    s,l = st
    ss,ll = [s],[l]
    for i in range(1,a+1):
        ss.append(add[ss[-1],col])
        ll.append(l+i)
    return np.concatenate(ss),np.concatenate(ll)

bad = np.isin(np.arange(32),[3,6,12])
extra = np.isin(np.arange(32),[15,21,24])
def children(level,a,cols,h,ok,maps):
    d,wt,add,_,_,_ = tables(h)
    seen,nxt = set(),{}
    for old,st in level.items():
        s,l = st
        cand = cols
        for i in range(1,a+1):
            delta = cand if i==1 else add[cand,cand]
            v = add[s[:,None],delta]
            cand = cand[~np.any(ok[v] & bad[wt[v]+l[:,None]+i],axis=0)]
        for col in cand.tolist():
            t = tuple(sorted((*old,col)))
            if t not in seen:
                orbit = np.sort(maps[:,t],axis=1)
                seen.update(map(tuple,orbit.tolist()))
                nxt[t] = append(st,col,a,add)
    return nxt

# Mark an affine basis of the cap-two part. Turn 1 excludes rank <=3,
# and rank 4 can survive only with exactly six cap-two points.
heavy = {}
for h in (5,6):
    d,wt,add,_,maps,cols = tables(h)
    ok = np.ones(3**h,bool)
    level = {():base}
    for size in range(h,11):
        if not level:
            break
        if size >= 6:
            heavy[h,size] = list(level)
        level = children(level,2,cols,h,ok,maps)

stats = Counter()
survivors = []
for (b,o,z),nprof in sorted(P.items()):
    for hr in (5,6):
        for H in heavy.get((hr,b),[]):
            # If a cap-one column increases the rank, mark that column as
            # the last pivot. Cap-zero columns remain wholly unrestricted.
            for grow in range(1+int(hr==5 and o>0)):
                h = hr+grow
                d,wt,add,perms,maps,cols = tables(h)
                pc = (2,)*hr+(1,)*grow
                ok = np.all(d<=pc,axis=1)
                stab = np.array([i for i,p in enumerate(perms)
                                 if (not grow or p[-1]==h-1)
                                 and tuple(sorted(int(maps[i,v]) for v in H))==H])
                st = base
                for v in H:
                    st = append(st,v,2,add)
                level = {():st}
                for depth in range(o-grow):
                    level = children(level,1,cols,h,ok,maps[stab])
                    if not level:
                        break
                for L,(s,l) in level.items():
                    stats[b,o,z,"miss"] += 1
                    if np.any(ok[s] & extra[wt[s]+l]):
                        stats[b,o,z,"extra"] += 1
                    else:
                        survivors.append((pc,H,L,z))
                        stats[b,o,z,"left"] += 1
    print((b,o,z), "marked classes missing 3/6/12, closed by 15/21/24, left:",
          *(stats[b,o,z,key] for key in ("miss","extra","left")),flush=True)

# Negative barycentric columns are encoded least-significant trit first.
# A record is (pivot caps, extra cap-two columns, extra cap-one columns,
# number of unrestricted cap-zero columns).
with open("egz76_marked_survivors.json","w") as f:
    json.dump(survivors,f)
print("remaining by (pivot caps, heavy extras, light extras, zeros):",
      Counter((tuple(pc),len(H),len(L),z) for pc,H,L,z in survivors))
print("records",len(survivors),"first 20",survivors[:20])
```
