```python
from itertools import product, permutations, combinations
from functools import reduce
from math import gcd, sqrt
from collections import Counter
import numpy as np
from scipy.spatial import ConvexHull

# Can coarse-mesh lower bounds be made independent of the direction net?
# For any mask, its shadow contains the shadow of each convex subcluster.
# Shadows of projection-disjoint convex subclusters can also be added.
# Explore these lower bounds, using exact integer visibility predicates.
def mesh(n):
    cells=[]
    for p in product(range(n),repeat=3):
        for perm in permutations(range(3)):
            v=list(p); vs=[tuple(v)]
            for j in perm:
                v[j]+=1; vs.append(tuple(v))
            if all(a<=b<=c for a,b,c in vs):
                cells.append(tuple((n-b,n-a+b-c,c-a) for a,b,c in vs))
    return cells

n=2
cells=mesh(n)
C=len(cells); U=2**C-1
def canon(v):
    v=tuple(map(int,v))
    g=reduce(gcd,map(abs,v))
    return tuple(x//g for x in v) if g else v

clusters={}
for s in range(1,U+1):
    vs=np.array(sorted({p for i,T in enumerate(cells) if (s>>i)&1 for p in T}))
    H=ConvexHull(vs)
    # Exact lattice normalized volume: tetrahedralize the Qhull boundary
    # from a vertex and sum absolute integer determinants.
    a,b,c=vs[H.simplices].transpose(1,0,2)
    normals=np.cross(b-a,c-a)
    volume6=np.abs(((a-vs[0])*normals).sum(axis=1)).sum()
    assert volume6>=2*s.bit_count()
    if volume6==2*s.bit_count():
        clusters[s]=(vs[H.vertices],normals)
print("convex clusters by size",Counter(s.bit_count() for s in clusters))

def cone(vs,ws):
    dif=np.unique((vs[:,None,:]-ws[None,:,:]).reshape(-1,3),axis=0)
    normals=set()
    for i in range(len(dif)):
        N=np.cross(dif[i],dif[:i])
        signs=N@dif.T
        for sign in [-1,1]:
            normals.update(canon(sign*v) for v in N[(sign*signs).min(axis=1)>=0] if v.any())
    assert normals
    return np.array(sorted(normals))
pairs={(s,t):cone(vs,ws) for s,(vs,_) in clusters.items() for t,(ws,_) in clusters.items()
       if s<t and not s&t}
dirs=np.array([v for v in product(range(-8,9),repeat=3) if any(v)
               and next(x for x in v if x)>0 and canon(v)==v])
D=(dirs**2).sum(axis=1)
# A cluster projects to sum_F |cross_F.d| / (4 n^2 ||d||).
# Relative to threshold/8, its area is sqrt(2)*sum_F |cross_F.d|/||d||
# for n=2. An integral numerator lets us compare all bounds exactly.
value={s:np.abs(dirs@N.T).sum(axis=1) for s,(_,N) in clusters.items()}
separate={}
for pair,N in pairs.items():
    dots=dirs@N.T
    separate[pair]=(dots.min(axis=1)<=0)&(dots.max(axis=1)>=0)
cuts={s:[t for t in clusters if t&s==t] for s in range(1,U+1)}
def summarize(name,B):
    bad=2*B**2 < (np.array([s.bit_count() for s in range(1,U+1)])[:,None]**2)*D
    failures=np.where(bad.any(axis=1))[0]+1
    print(name,"failed masks",len(failures),"by size",Counter(int(s).bit_count() for s in failures))
    rat=B*np.sqrt(2/D)/np.array([s.bit_count() for s in range(1,U+1)])[:,None]
    worst=np.unravel_index(rat.argmin(),rat.shape)
    i,j=worst
    print("worst",int(i+1),dirs[j].tolist(),"ratio",rat[worst],
          "tight mask-ray pairs",np.count_nonzero(2*B**2==(np.array([s.bit_count() for s in range(1,U+1)])[:,None]**2)*D))
    if len(failures)<=50:
        print("failing masks",failures.tolist())
single=np.stack([np.maximum.reduce([value[t] for t in cuts[s]]) for s in range(1,U+1)])
summarize("one convex subcluster",single)
packed=single.copy()
def pack(s,i,ts,ok,v):
    if i==len(candidates) or not np.any(ok): return
    t=candidates[i]
    pack(s,i+1,ts,ok,v)
    if s&t: return
    for q in ts:
        ok=ok&separate[min(q,t),max(q,t)]
    if not np.any(ok):return
    s=s|t; v=v+value[t]
    packed[s-1]=np.maximum(packed[s-1],np.where(ok,v,0))
    pack(s,i+1,ts+[t],ok,v)
candidates=list(clusters)
pack(0,0,[],np.ones(len(D),dtype=bool),0)
for s in range(1,U+1):
    for i in range(C):
        if s&(1<<i) and s!=1<<i:
            packed[s-1]=np.maximum(packed[s-1],packed[(s^(1<<i))-1])
summarize("disjoint convex packing",packed)
```
