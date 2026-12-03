```python
from itertools import product, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import numpy as np

# Joint boxes from turn 2. X is determined by Y here except that the
# second joint box can also occur under a tighter first-screen bound.
# Instead of reconstructing X, use the printed population upper bounds.
boxes = [
 ((0,15,15,15,15,15,15,0),(3,33,33,33,33,33,33,3)),
 ((0,15,15,14,15,14,14,1),(3,33,33,31,33,31,31,5)),
 ((0,15,15,13,15,13,13,2),(3,33,33,29,33,29,29,7)),
 ((1,14,14,14,14,14,14,1),(5,31,31,31,31,31,31,5)),
 ((0,15,15,12,15,12,12,3),(3,33,33,27,33,27,27,9)),
 ((1,14,14,13,14,13,13,2),(5,31,31,29,31,29,29,7))]
P = [tuple(sum(((i >> p[b]) & 1) << b for b in range(3)) ^ f
           for i in range(8)) for p in permutations(range(3)) for f in range(8)]
faces = defaultdict(list)
for u in product(range(17),repeat=4):
    h = sum(u)
    if h%16==0 and h<=48:
        faces[h,(u[1]+u[3])%16,(u[2]+u[3])%16].append(u)
W = np.array([u+v for (h,y,z),us in faces.items() for u in us
              for v in faces.get((48-h,-y%16,-z%16),())],dtype=np.int16)*2
assert np.all(W.sum(1)==96)

# T marks vertices with at least two distinct singleton directions away
# from their bulk. For even j, the bulk tag does not affect the tag sum.
# At such a vertex with A>=5, every tag sum occurs if 2<=j<=A-2:
# on the smaller side of the selection/complement choose zero, one,
# or two distinct singletons, filling with bulk. floor(A/2)<=bulk
# for s<=3, except at A=5,s=3 where floor(A/2)=bulk as well.
def choices_single_count(s,b):
    attain = set(range(b+1))
    if s==3:
        attain.update(range(3,b+4))
    return attain
locals_ = []
for s in range(4):
    for b in range(34):
        if b==0 and s: continue
        att=choices_single_count(s,b)
        if 32 in att: continue
        y=next(j-1 for j in range(1,17) if 2*j not in att)
        locals_.append((b+s,y,int(s>=2)))

for Y,Amax in boxes:
    V=W[(W<=Amax).all(axis=1)]
    stab=[p for p in P if tuple(Amax[i] for i in p)==Amax
          and tuple(Y[i] for i in p)==Y]
    stats=Counter()
    left_examples=[]
    for T in product(range(2),repeat=8):
        if any(tuple(T[i] for i in p)<T for p in stab): continue
        dom=[sorted({a for a,y,t in locals_ if a<=am and y<=ym and t==ti})
             for am,ym,ti in zip(Amax,Y,T)]
        if any(not d for d in dom): continue
        top=tuple(d[-1] for d in dom)
        if sum(top)<191: continue
        stats["eligible T orbits"]+=1
        # Each cut is a sufficient condition predicate A >= cut.
        cuts=[]
        for i,ti in enumerate(T):
            if not ti: continue
            U=V[(V[:,i]>=2)&(V[:,i]+2<=top[i])&(V<=top).all(axis=1)].copy()
            U[:,i]=np.maximum(U[:,i]+2,5)
            if len(U): cuts.append(U)
        cuts=np.unique(np.vstack(cuts),axis=0) if cuts else np.empty((0,8),np.int16)
        # Tighten each cut to attainable populations. Branch only to
        # actual populations when falsifying a coordinate of the cut.
        C=cuts.copy()
        for i,d in enumerate(dom):
            arr=np.array(d+[1000])
            C[:,i]=arr[np.searchsorted(arr,C[:,i])]
        C=np.unique(C[(C<=top).all(axis=1)],axis=0)
        pred=[{a:(d[k-1] if k else -1000) for k,a in enumerate(d)}
              for d in dom]
        prev=np.array([[pred[i][int(x)] for i,x in enumerate(row)] for row in C],
                      dtype=np.int16).reshape((-1,8))
        survivors=set()
        seen=set()
        def visit(t):
            if t in seen or sum(t)<191: return
            seen.add(t)
            ix=np.flatnonzero((C<=t).all(axis=1))
            if not len(ix):
                survivors.add(t)
                return
            slack=sum(t)-191
            drops=np.array(t,dtype=np.int16)-prev[ix]
            valid=drops<=slack
            n=valid.sum(axis=1)
            k=np.argmin(1024*n-(np.minimum(drops,slack+1)*valid).sum(axis=1))
            for i in np.flatnonzero(valid[k]):
                visit(t[:i]+(int(prev[ix[k],i]),)+t[i+1:])
        visit(top)
        stats["visited boxes"]+=len(seen)
        if survivors:
            stats["surviving T orbits"]+=1
            stats["surviving leaf boxes"]+=len(survivors)
            stats["max leaf population"]=max(stats["max leaf population"],
                                              max(map(sum,survivors)))
            left_examples.append((sum(T),''.join(map(str,T)),len(survivors),
                                  max(map(sum,survivors))))
    print("Y",Y,"even witness pool",len(V),dict(stats),flush=True)
    print("surviving T-orbits by number of marked vertices:",
          sorted(Counter(a for a,_,_,_ in left_examples).items()),
          "first samples:",left_examples[:8],flush=True)
```
