```python
from pathlib import Path
import pickle, shutil
import numpy as np
from itertools import combinations, groupby
from collections import Counter
from math import prod

w = Path("/tmp/harborth12_8h4axep_")
d = np.load(w/"inner.npz")
S,T,cost,add,pop = (d[k] for k in ("S","T","cost","add","pop"))
with open(w/"profiles.pkl","rb") as f:
    profiles = pickle.load(f)
print("compilers:", [(x,shutil.which(x)) for x in ("g++","clang++","cc")])
print("residual size partitions:",len(set(s for s,_ in profiles)),flush=True)

# Choose a count pattern which forces its nontrivially sampled fibers
# into cosets of a common index-two subgroup. Kneser excludes every
# stabilizer of index >=4 for this pattern, even before seeing the shapes.
def compositions(s):
    out=[]
    rest=np.cumsum(s[::-1])[::-1].tolist()+[0]
    def rec(i,left,j):
        if i==len(s):
            out.append(j)
        else:
            for k in range(max(0,left-rest[i+1]),min(s[i],left)+1):
                rec(i+1,left-k,j+(k,))
    rec(0,12,())
    return np.array(out,dtype=np.int16)

stats=Counter()
records=[]
for s,gg in groupby(profiles,key=lambda p:p[0]):
    rows=np.array([r for _,r in gg],dtype=np.int16)
    J=compositions(s)
    C=sum(cost[k,J[:,i]].astype(np.int16) for i,k in enumerate(s))
    good=np.all(C[:,:4] >= [15,7,3,3],axis=1)
    G=J[good]
    active=(G>0)&(G<np.array(s))
    # If some active fibers are single-coset, which parity profiles remain?
    # Other fibers can split in s_i+1 ways, counting both labelled sides.
    weights=np.prod(np.where(active,2,1+np.array(s)),axis=1,dtype=np.int64)
    order=sorted(range(len(G)),key=lambda i:(int(weights[i]),-int(active[i].sum()),tuple(G[i])))
    # Same mod-3 residues yield identical tests on every outer label tuple.
    seen=set()
    keys=[]
    for i in order:
        k=bytes((G[i]%3).astype(np.uint8))
        if k not in seen:
            seen.add(k)
            keys.append(i)
    order=np.array(keys,dtype=int)
    chosen=np.full(len(rows),-1)
    for h in range(0,len(order),128):
        I=np.flatnonzero(chosen<0)
        if not len(I):break
        ix=order[h:h+128]
        Z=G[ix].T
        ok=((rows[I]%3 @ Z)%3==0)&((rows[I]//3 @ Z)%3==0)
        sub=np.flatnonzero(ok.any(axis=1))
        chosen[I[sub]]=ix[ok[sub].argmax(axis=1)]
    for row,i in zip(rows,chosen):
        row=tuple(map(int,row))
        if i<0:
            stats[len(s),"other"]+=1
            records.append((s,row,None))
        else:
            stats[len(s),"anchor"]+=1
            stats[len(s),"raw"]+=int(weights[i])//2
            stats["inactive_mass",sum(k for k,a in zip(s,active[i]) if not a and k>1)]+=1
            records.append((s,row,tuple(map(int,G[i]))))
with open(w/"anchors.pkl","wb") as f:pickle.dump(records,f)
print("support: common-index-2 anchor found, no anchor, anchored binary profiles before further pruning")
for m in range(4,10):
    print(m,[stats[m,k] for k in ("anchor","other","raw")])
print("unforced nonsingleton mass:",sorted((x[1],v) for x,v in stats.items() if x[0]=="inactive_mass"))
print("first unanchored:",[(s,r) for s,r,j in records if j is None][:8])
```

