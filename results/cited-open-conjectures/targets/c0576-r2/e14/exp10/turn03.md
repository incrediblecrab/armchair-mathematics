```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

# A necessary star cut on effective heights v=c+optional_double:
# on contracting a central point p and normalizing the atom heights,
# the resulting nef surface has top t+2, central line t, t=h-sum_{i at p}c_i.
# One mandatory X-double at p plus all optional doubles costs 4 each
# in the surface square. Nonnegative square implies sum_{i at p} v_i <= h.
# Discard v=1 entries for now: they cannot increase the surface score.
edges=list(combinations(range(6),2)) # index 5 is infinity
ei={e:i for i,e in enumerate(edges)}
def match(*es): return frozenset(ei[tuple(sorted(e))] for e in es)
K=match((0,5),(1,2),(3,4))
X=match((0,4),(1,5),(2,3))
perms=[tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in edges)
       for p in permutations(range(6))]
def c2(x): return x*(x-1)//2
def orbits(h):
    ans=set()
    def visit(start, vals, rem, sq, score):
        if score>c2(h-1):
            ans.add(tuple(vals))
        for e in range(start,15):
            i,j=edges[e]
            for v in range(2,min(rem[i],rem[j])+1):
                if sq+v*v>h*h+1: break
                rem[i]-=v; rem[j]-=v; vals[e]=v
                visit(e+1,vals,rem,sq+v*v,score+c2(v))
                rem[i]+=v; rem[j]+=v; vals[e]=0
    visit(0,[0]*15,[h]*6,0,0)
    reps=[]
    n=len(ans)
    while ans:
        a=min(ans)
        orb={tuple(a[i] for i in p) for p in perms}
        reps.append((a,len(orb)))
        ans.difference_update(orb)
    return n,reps

# Fractional cover of central edge heights c with total h is necessary
# on [empty,T]. Dual fractional matchings have half-integral vertices:
# disjoint single edges and odd cycles weighted one half.
from itertools import chain
def packs(verts):
    if not verts:
        yield (0,)*15
        return
    i,*rest=verts
    yield from packs(rest)
    for k in (2,3,5):
        for js in combinations(rest,k-1):
            for order in permutations(js):
                if k>2 and order[0]>order[-1]: continue
                cyc=(i,)+order
                use=[ei[tuple(sorted((u,v)))] for u,v in zip(cyc,cyc[1:]+(i,))]
                for sub in packs([j for j in rest if j not in js]):
                    b=list(sub)
                    for e in use: b[e]+=1
                    yield tuple(b)
pack=list(set(packs(list(range(6)))))
import numpy as np
P=np.asarray(pack,dtype=np.int16)
print("doubled fractional matchings",len(P),flush=True)
for h in range(3,9):
    n,reps=orbits(h)
    # Maximally relax the optional doubles: allow every non-X core edge
    # to be doubled, and forget volume loss and K-plane assignment here.
    # Counts after cover are labelled, for fixed translated matching X.
    good=[]; labelled=0
    for a,size in reps:
        orb={tuple(a[i] for i in p) for p in perms}
        vs=np.array(sorted(orb),dtype=np.int16)
        cs=vs-((vs>0) & np.array([i not in X for i in range(15)]))
        ok=(cs@P.T).max(axis=1)<=2*h
        if np.any(ok):
            good.append((a,int(ok.sum())))
            labelled+=int(ok.sum())
    print("h",h,"star+square cores",n,"S6 orbits",len(reps),
          "relaxed cover survivors",labelled,"orbits represented",len(good),
          "weight patterns",sorted({tuple(sorted((x for x in a if x),reverse=True)) for a,_ in good}),
          flush=True)
```
