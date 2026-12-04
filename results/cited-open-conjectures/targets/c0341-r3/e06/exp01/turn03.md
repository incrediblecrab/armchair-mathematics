```python
import itertools as it
import time
from collections import Counter
import numpy as np

def four_vertex_separators(k):
    # Strengthen the small-core test: fill a width-four elimination order
    # with legal auxiliary edges, then try a universal extension over each K5.
    M, g, B = 2*k+1, 2*k+3, k+1
    start = time.monotonic()
    E = list(it.combinations(range(4),2))
    E5 = list(it.combinations(range(5),2))
    faces = [tuple(i for i in range(5) if i!=v) for v in range(4)]
    perms = list(it.permutations(range(4)))
    ep = [[E.index(tuple(sorted((s[i],s[j])))) for i,j in E] for s in perms]
    masks = [z for z in range(1<<M) if z.bit_count()==k]
    def column_type(v):
        return tuple(sorted(sum(((a>>j)&1)<<i for i,a in enumerate(v)) for j in range(M)))
    def orbits(v,groups):
        if len(v)==4:
            yield v
            return
        for z in masks:
            if all(not (q&~z) or (q&z)<((q&~z)&-(q&~z)) for q in groups):
                yield from orbits(v+(z,),tuple(a for q in groups for a in (q&z,q&~z) if a))
    vs = list(orbits((),((1<<M)-1,)))
    bytype = {column_type(v):i for i,v in enumerate(vs)}
    typperm = np.array([[bytype[column_type(tuple(v[j] for j in s))] for v in vs]
                        for s in perms])
    ds = [tuple((v[i]^v[j]).bit_count()//2 for i,j in E) for v in vs]
    def tri(a,b,c):
        return max(a,b,c)*2<=a+b+c<=g
    tris = [[E.index(e) for e in it.combinations(s,2)] for s in it.combinations(range(4),3)]
    rs = [r for r in it.product(range(1,B+1),repeat=6)
          if all(tri(*(r[j] for j in s)) for s in tris)]
    ri = {r:i for i,r in enumerate(rs)}
    canon = {}
    bases = []
    for r in rs:
        r0,pi = min((tuple(r[e] for e in ix),j) for j,ix in enumerate(ep))
        if r==r0:
            bases.append(r)
        canon[r] = (ri[r0],pi)
    # good[r,t] says the palette orbit t can safely be used on boundary r.
    good = np.zeros((len(rs),len(vs)),dtype=bool)
    for t,d in enumerate(ds):
        for r in it.product(*(range(max(1,a),a+2) for a in d)):
            if r in ri:
                good[ri[r],t] = True
    # For each parent type store actual, jointly attainable four child types
    # and the labels the four new spokes can take.
    extensions = []
    for t,v in enumerate(vs):
        ex = set()
        for z in masks:
            w = v+(z,)
            d = tuple((a^z).bit_count()//2 for a in v)
            ch = tuple(bytype[column_type(tuple(w[i] for i in f))] for f in faces)
            ex.add((d,ch))
        ed = np.array([a for a,b in sorted(ex)],dtype=np.int8)
        et = np.array([b for a,b in sorted(ex)],dtype=np.int16)
        extensions.append((ed,et))
    sp = list(it.product(range(1,B+1),repeat=4))
    records = []
    for r in bases:
        ss = [s for s in sp if all(tri(r[h],s[i],s[j]) for h,(i,j) in enumerate(E))]
        assert ss
        child = []
        for s in ss:
            labels = dict(zip(E,r))
            labels.update({(i,4):s[i] for i in range(4)})
            child.append([ri[tuple(labels[e] for e in it.combinations(f,2))] for f in faces])
        S,C = np.array(ss,dtype=np.int8),np.array(child,dtype=np.int16)
        for t in np.flatnonzero(good[ri[r]]):
            ed,et = extensions[t]
            ok = ((ed[None,:,:]<=S[:,None,:]) & (ed[None,:,:]+1>=S[:,None,:])).all(axis=2)
            records.append((ri[r],t,C,et,ok))
    print("k",k,"ordered eligible tetrahedra",len(rs),"up to S4",len(bases),
          "coloring orbits",len(vs),"root records",len(records),flush=True)
    for h in range(16):
        ng = good.copy()
        missed = []
        for i,t,C,et,ok in records:
            if not good[i,t]:
                continue
            ext = ok.copy()
            for a in range(4):
                ext &= good[C[:,a,None],et[None,:,a]]
            if not ext.any(axis=1).all():
                ng[i,t] = False
        for r in rs:
            i,j = canon[r]
            if ri[r]!=i:
                ng[ri[r]] = ng[i,typperm[j]]
        assert not (ng & ~good).any()
        print("height",h+1,"palette laws retained",int(ng.sum()),
              "surviving labels",int(ng.any(axis=1).sum()),
              "empty canonical examples",[r for r in bases if not ng[ri[r]].any()][:4],
              "canonical size histogram",sorted(Counter(int(ng[ri[r]].sum()) for r in bases).items()),
              "seconds",round(time.monotonic()-start,2),flush=True)
        if np.array_equal(ng,good):
            break
        good = ng

for k in (2,3):
    four_vertex_separators(k)
```
