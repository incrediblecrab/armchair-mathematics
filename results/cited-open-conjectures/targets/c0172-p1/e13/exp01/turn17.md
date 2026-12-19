```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import math
import numpy as np

def edge(a,b):
    return min(a,b),max(a,b)

@lru_cache(None)
def core_words(n):
    rows=[(0,)]
    for _ in range(1,n):
        rows=[w+(c,) for w in rows for c in range(min(4,max(w)+2))]
    w=np.array(rows,np.uint8)
    return w,1<<w,np.array([math.perm(4,max(u)+1) for u in rows],np.int64)

pc=np.array([i.bit_count() for i in range(16)],np.uint8)

def examine(n,outer,faces):
    holes=[f for f in faces if len(f)>3]
    h=len(holes)
    base={edge(f[i-1],v) for f in (outer,)+faces for i,v in enumerate(f)}
    orig=[tuple(b if a==v else a for a,b in base if v in (a,b)) for v in range(n)]
    inc=[tuple(i for i,f in enumerate(holes) if v in f) for v in range(n)]
    need=[min(3,len(orig[v])+len(inc[v])) for v in range(n)]
    tail=list(product(range(4),repeat=h))
    full=(1<<len(tail))-1
    w,bits,weight=core_words(n)
    old=np.column_stack([np.bitwise_or.reduce(bits[:,ns],axis=1) for ns in orig])
    corelo=np.ones(len(w),bool)
    for v in range(n):
        if len(orig[v])<4:corelo &= pc[old[:,v]]>=len(orig[v])
    internal=np.ones(len(w),bool)
    for f in holes:
        internal &= pc[np.bitwise_or.reduce(bits[:,f],axis=1)]>=3

    @lru_cache(None)
    def table(v,o,split):
        # If split>=0, ONLY that face-center is provisionally permitted
        # different colors at different corners. Its own star is unchanged.
        js=inc[v]
        loosen=split in js
        active=tuple(j for j in js if j!=split)
        threshold=need[v]-int(loosen)
        return sum(1<<a for a,y in enumerate(tail)
                   if (o|sum(1<<c for c in {y[j] for j in active})).bit_count()>=threshold)

    total=lowvalid=joint_orbits=gaps=separate=0
    strongest=None; stats=Counter()
    for ix in np.flatnonzero(internal):
        o=tuple(map(int,old[ix]))
        constrained=[v for v in range(n) if o[v].bit_count()<need[v]]
        rows=[table(v,o[v],-1) for v in constrained]
        good=full
        for r in rows:good &= r
        if good:
            q=good.bit_count()*int(weight[ix])
            total+=q;lowvalid+=q*int(corelo[ix]);joint_orbits+=1
            continue
        if not all(rows):continue
        gaps+=1
        # Face j is essential for this fixed word if relaxing ONLY its
        # shared-color consistency allows every final star to pass.
        critical=[]
        for j in range(h):
            a=full
            for v in constrained:a &= table(v,o[v],j)
            if a:critical.append(j)
        if len(critical)<2:continue
        separate+=1
        found=[]
        for k in range(2,len(rows)+1):
            for ids in combinations(range(len(rows)),k):
                fmask=sum(1<<i for i in ids)
                if any(m&fmask==m for m in found):continue
                a=full
                for i in ids:a &= rows[i]
                if a:continue
                found.append(fmask)
                vs=tuple(constrained[i] for i in ids)
                essential=[]
                for j in range(h):
                    x=full
                    for v in vs:x &= table(v,o[v],j)
                    if x:essential.append(j)
                if len(essential)<2:continue
                stats[len(vs),len(essential)]+=1
                rank=(len(essential),len(vs),int(corelo[ix]),-len(constrained))
                if strongest is None or rank>strongest[0]:
                    strongest=rank,tuple(map(int,w[ix])),vs,tuple(essential),tuple(critical)
    print("order",n+h,"core edges",sorted(base),"outer",outer,
          "center rims (in order)",holes,
          "core orbits satisfying internal stars",int(internal.sum()),
          "core orbits with joint extension",joint_orbits,
          "fixed core orbits individually feasible but jointly impossible",gaps,
          "of which >=2 individually essential face correlations",separate,
          "minimal conflict histogram (stars,essential faces)",sorted(stats.items()),flush=True)
    print("unrestricted labeled valid maps",total,
          "with every originally low core star passing before filling",lowvalid,
          "with at least one originally deficient low star",total-lowvalid,flush=True)
    if strongest:
        rank,u,vs,essential,crit=strongest
        def ok(v,y):
            return len({u[a] for a in orig[v]}|{y[j] for j in inc[v]})>=need[v]
        hist=Counter(sum(1<<i for i,v in enumerate(vs) if ok(v,y)) for y in tail)
        fullpass=(1<<len(vs))-1
        assert hist[fullpass]==0
        assert all(hist[fullpass^(1<<i)] for i in range(len(vs)))
        print("explicit fixed-word obstruction",u,"targets",vs,"essential rim indices",essential,
              "also essential to all final stars",crit,
              "target pass-mask histogram, bit i for targets[i]",sorted(hist.items()),
              "one lift for each omitted target",
              [next(y for y in tail if all(ok(v,y) for v in vs if v!=drop)) for drop in vs],flush=True)

    # Independent unrestricted integer count by variable elimination, on the
    # assembled graph alone. No markings, orbit weights or face tables here.
    N=n+h
    ns=[set(k) for k in orig]+[set(f) for f in holes]
    for j,f in enumerate(holes,n):
        for v in f:ns[v].add(j)
    factors=[]
    for nei in ns:
        scope=tuple(sorted(nei))
        arr=np.zeros((4,)*len(scope),np.uint8)
        for i in range(len(scope)):
            shp=[1]*len(scope);shp[i]=4
            arr|=np.array([1,2,4,8],np.uint8).reshape(shp)
        factors.append((scope,(pc[arr]>=min(3,len(scope))).astype(np.int64)))
    remaining=set(range(N));width=0
    while remaining:
        def score(v):
            return len(set().union(*(s for s,a in factors if v in s)))
        v=min(remaining,key=lambda j:(score(j),j));remaining.remove(v)
        active=[(s,a) for s,a in factors if v in s]
        factors=[(s,a) for s,a in factors if v not in s]
        if not active:
            factors.append(((),np.array(4,dtype=np.int64)));continue
        S=tuple(sorted(set().union(*(s for s,a in active))));width=max(width,len(S))
        acc=np.ones((4,)*len(S),np.int64)
        for s,a in active:acc*=a.reshape(tuple(4 if i in s else 1 for i in S))
        factors.append((tuple(i for i in S if i!=v),acc.sum(axis=S.index(v))))
    independent=math.prod(int(a) for s,a in factors)
    assert total==independent
    print("independent elimination count",independent,"max factor scope",width,flush=True)

examine(7,(0,1,2),((0,1,2,3,4),(0,2,6,4,5),(0,4,5),(2,3,6),(3,4,6)))
examine(11,(0,1,7,3,5,7,8),
        ((0,1,7,8),(2,5,4,6),(2,5,9),(2,6,9),(3,4,5),
         (3,4,10,7),(4,6,10),(5,7,6,9),(6,7,10)))
```
