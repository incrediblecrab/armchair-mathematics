```python
# Optimize adaptive parity-comparison trees with five-bit odd leaves.
# On a path of k comparisons, its forest components each have one surviving
# sign. Edge characters span all even subsets in each component. Consequently
# a leaf monomial S times its path indicator has max degree k + |S xor E|,
# where E consists of the even-sized components. We disallow cancellation
# between different paths here, but impose no other restrictions up to depth 5.
import numpy as np
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as Q

def table_data():
    odds=[s for s in range(32) if s.bit_count()%2]
    W=np.array([[(-1)**((v&s).bit_count()) for s in odds] for v in range(16)],np.int16)
    a=(1-2*((np.arange(65536)[:,None]>>np.arange(16))&1)).astype(np.int16)@W
    singles=np.abs(a[:,[odds.index(1<<j) for j in range(5)]])
    data={}
    for e in range(6):
        E=(1<<e)-1
        v=np.hstack([np.sort(singles[:,:e],axis=1)[:,::-1],
                     np.sort(singles[:,e:],axis=1)[:,::-1]])
        for h in range(6):
            ok=(a[:,[(s^E).bit_count()>h for s in odds]]==0).all(axis=1)
            rows=np.unique(v[ok],axis=0)
            data[e,h]=[tuple(map(int,r)) for r in rows if not np.any(
                np.all(rows>=r,axis=1)&np.any(rows>r,axis=1))]
    return data
data=table_data()

# Distinguished components are (parity of size, absolute effective weight).
# Arbitrarily many untouched coordinates (1,1) are implicit.
@lru_cache(None)
def terminal(k,state):
    best=(-10**6,None)
    for mask in range(1<<len(state)):
        if mask.bit_count()>5: continue
        take=[v for j,v in enumerate(state) if mask>>j&1]
        ew=sorted([w for p,w in take if not p],reverse=True)
        ow=sorted([w for p,w in take if p]+[1]*(5-len(take)),reverse=True)
        h=5-k-sum(not p for p,w in state)+len(ew)
        if h<0: continue
        weights=ew+ow
        for row in data[len(ew),h]:
            val=sum(x*y for x,y in zip(row,weights))
            if val>best[0]: best=(val,(tuple(weights),row,mask))
    return best

@lru_cache(None)
def dp(k,state,depth):
    val,rec=terminal(k,state)
    best=Q(val,16),('leaf',rec)
    if k==depth: return best
    v=state+((1,1),)*2
    pairs=set()
    for i,j in combinations(range(len(v)),2):
        vi,vj=v[i],v[j]
        pair=tuple(sorted((vi,vj)))
        if pair in pairs: continue
        pairs.add(pair)
        # Ordinary fresh coordinates not used remain implicit.
        rest=[a for u,a in enumerate(state) if u not in (i,j)]
        p=vi[0]^vj[0]
        children=[]
        for w in (vi[1]+vj[1],abs(vi[1]-vj[1])):
            s=tuple(sorted(rest+([] if (p,w)==(1,1) else [(p,w)])))
            children.append((s,dp(k+1,s,depth)[0]))
        gain=sum(a for s,a in children)/2
        if gain>best[0]:
            best=gain,('compare',vi,vj,children)
    return best

for depth in range(6):
    val,rec=dp(0,(),depth)
    print("depth",depth,"best",val,"root",rec)
def trace(k,s,depth):
    val,rec=dp(k,s,depth)
    print(" "*k,"k",k,"state",s,"value",val,rec[:3] if rec[0]=='compare' else rec)
    if rec[0]=='compare':
        for t,_ in rec[-1]: trace(k+1,t,depth)
trace(0,(),5)
```
