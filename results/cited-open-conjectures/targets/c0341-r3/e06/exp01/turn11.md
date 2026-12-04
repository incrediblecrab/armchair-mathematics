```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# On 12 terminals an eligible nonbipartite unit skeleton contains C9 or
# C11. Turn 10 handled C9. Complete the metric on C11 plus one extra
# terminal. A unit chord spanning three rim steps gives a C9 immediately.
start = time.monotonic()
n = 11
edges = list(it.combinations(range(n), 2))
idx = {e:i for i,e in enumerate(edges)}
def tri(a,b,c):
    return 2*max(a,b,c) <= a+b+c <= 9

dom = []
for i,j in edges:
    a,b = j-i, n-(j-i)
    even,odd = (a,b) if a%2==0 else (b,a)
    opts = [p for p in range(1,5) if 9-odd <= 2*p <= even]
    if min(a,b)==1:
        opts = [4]
    elif min(a,b)==3:
        opts.remove(4)
    dom.append(tuple(opts))
print("C11 rim pair domains without unit C9",dict(Counter(dom)),flush=True)

words = []
def words_dfs(v):
    if len(v)==n:
        if tri(v[-1],v[0],4):
            words.append(v)
        return
    for z in range(1,5):
        if not v or tri(v[-1],z,4):
            words_dfs(v+(z,))
words_dfs(())
def canon(w):
    return min(a[j:]+a[:j] for a in (w,w[::-1]) for j in range(n))
reps = sorted({canon(w) for w in words})
print("spoke words compatible with all unit rim edges",len(words),
      "dihedral representatives",len(reps),flush=True)

masks = [a for a in range(128) if a.bit_count()==3]
d = np.array([[(a^b).bit_count()//2 for b in masks] for a in masks],dtype=np.int8)
nei = [[j for j in range(35) if d[i,j]==3] for i in range(35)]
cols = []
def palette(v,groups):
    if len(v)==n:
        if d[v[-1],v[0]]==3:
            cols.append(v)
        return
    for j in (nei[v[-1]] if v else range(35)):
        z=masks[j]
        if all(not (q&~z) or (q&z)<((q&~z)&-(q&~z)) for q in groups):
            palette(v+(j,),tuple(t for q in groups for t in (q&z,q&~z) if t))
palette((),(127,))
X=np.array(cols,dtype=int)
ds=np.array([d[X[:,i],X[:,j]] for i,j in edges]).T
def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
cover=[[0]+[bits((ds[:,e]>=p-1)&(ds[:,e]<=p)) for p in range(1,5)]
       for e in range(len(edges))]
domains=[np.array([(d[X[:,i]]>=p-1)&(d[X[:,i]]<=p) for p in range(1,5)])
         for i in range(n)]
print("C11 palette orbits",len(cols),flush=True)

def var(e,p):
    return 1+4*e+p-1
clauses=[]
for e,o in enumerate(dom):
    clauses.append([var(e,p) for p in o])
    clauses.extend([-var(e,a),-var(e,b)] for a,b in it.combinations(o,2))
for i,j,k in it.combinations(range(n),3):
    es=[idx[i,j],idx[i,k],idx[j,k]]
    for ps in it.product(*(dom[e] for e in es)):
        if not tri(*ps):
            clauses.append([-var(e,p) for e,p in zip(es,ps)])

counts=Counter()
boxhist=Counter()
fails=[]
for w in reps:
    os=[tuple(p for p in o if tri(p,w[i],w[j])) for (i,j),o in zip(edges,dom)]
    if not all(os):
        counts["locally ineligible"]+=1
        continue
    ext=np.logical_and.reduce([domains[i][w[i]-1] for i in range(n)])
    avail=bits(ext.any(axis=1))
    with Solver(name="g4",bootstrap_with=clauses) as s:
        for e,o in enumerate(os):
            for q in set(dom[e])-set(o):
                s.add_clause([-var(e,q)])
        boxes=0
        while s.solve():
            model=set(s.get_model())
            ps=[next(p for p in o if var(e,p) in model) for e,o in enumerate(os)]
            ok=avail
            for e,p in enumerate(ps):
                ok &= cover[e][p]
            if not ok:
                fails.append((w,tuple(ps)))
                if len(fails)<=3:
                    print("integral complete-core failure: spokes",w,
                          "lex rim labels","".join(map(str,ps)),flush=True)
                break
            # Reuse the witness covering the largest box within these domains.
            ids=[]
            while ok:
                z=ok&-ok
                ids.append(z.bit_length()-1)
                ok ^= z
            ar=ds[ids]
            score=np.zeros(len(ids),dtype=int)
            for e,o in enumerate(os):
                if len(o)==2:
                    score+=ar[:,e]==min(o)
            t=ids[int(score.argmax())]
            z=int(np.flatnonzero(ext[t])[0])
            assert all(p-1<=d[cols[t][i],z]<=p for i,p in enumerate(w))
            assert all(p-1<=ds[t,e]<=p for e,p in enumerate(ps))
            s.add_clause([var(e,p) for e,o in enumerate(os) for p in o
                          if not p-1<=ds[t,e]<=p])
            boxes+=1
        else:
            counts["covered eligible word orbits" if boxes else "globally ineligible"]+=1
        boxhist[boxes]+=1
print("exact classification",dict(counts),"unresolved integral word orbits",len(fails),
      "number of boxes per word",sorted(boxhist.items()),
      "seconds",round(time.monotonic()-start,2),flush=True)
```
