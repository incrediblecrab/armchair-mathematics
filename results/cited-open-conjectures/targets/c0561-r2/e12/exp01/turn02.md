```python
from itertools import combinations
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def width(points):
    v = np.asarray(points, dtype=np.int16)
    if not len(v):
        return 0
    e = ((v[:,None] & v[None,:]) == v[:,None]) & (v[:,None] != v[None,:])
    return len(v) - int(np.count_nonzero(maximum_bipartite_matching(csr_matrix(e), perm_type="column") >= 0))

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def inc(a,b):
    return (a&b) not in (a,b)

# Complete the overlapping-pair test. Normalize the two width-90
# witnesses to 00 on {x,y} and {x,z}. The small x-slice lives on six
# coordinates; the other x-slice was classified in the preceding run.
L = [a for a in range(256) if a.bit_count()==4]
# Every triple trace in the 4-layer has at least five realizers, so
# deleting at most four cannot destroy one. Check the off-layer exceptions.
for a in (7,31):
    F = [a]+[b for b in L if inc(a,b)]
    print("exception",a,"min triple trace count",
          min(len({b&s for b in F}) for s in range(256) if s.bit_count()==3))
# Bound the small slice's shattering polynomial via the clique complex
# of its graph of shattered pairs. If <=5 edges, enumerate all graphs.
edges = [s for s in range(64) if s.bit_count()==2]
maxsh = max(sum(all(e in E for e in edges if e&s==e) for s in range(64))
            for E in combinations(edges,5))
print("six-point max total shattered sets with <=5 shattered pairs:",maxsh)
# |small|>=16, all six singletons active (width on 5 is 10), at least
# six pairs shattered by Sauer's |Sh|>=|small|. Hence h=(1,9,>=34,
# >=62,>=slice_h4), plus the slice anchors from the previous run.
slice_min = {66:(61,60),67:(64,64),68:(66,66),69:(68,68),70:(70,70)}
for N in range(86,91):
    # 14(6D9-t4)=756+63h2+48h3+14(h4+anchors)-84N, if h1=9.
    print("overlap N, lower bound on 14(6D9-t4)",N,
          min(756+63*34+48*62+14*(h+a)-84*N
              for f,(h,a) in slice_min.items() if f>=N-20))

# Fewer than two missing pairs: prune at the root before descending into
# the densest fiber. For every probe type compute the exact maximum width
# with one additional missing trace, also conditioned on selecting one
# of the two anchor sides. A width < N certifies shattering for that type.
def root(k,j):
    R=(1<<k)-1
    T=(1<<j)-1
    parts=[T,R^T,511^R]
    V=[a for a in range(512) if a&R!=T]
    def typ(a,blocks):
        return tuple((a&b).bit_count() for b in blocks)
    reps={}
    for s in range(512):
        if 2<=s.bit_count()<=4:
            reps.setdefault(typ(s,parts),s)
    capacities={}
    for key,s in reps.items():
        anchors=[None,s,511^s] if s.bit_count()==4 else [None]
        vs={a:[b for b in V if a is None or inc(a,b)] for a in anchors}
        ans={a:0 for a in anchors}
        seen=set()
        for u in subs(s):
            tag=typ(u,parts)
            if tag in seen:
                continue
            seen.add(tag)
            for a in anchors:
                if a is not None and (a not in V or a&s==u):
                    continue
                ans[a]=max(ans[a],int(a is not None)+width([b for b in vs[a] if b&s!=u]))
        capacities[key]=tuple(ans[a] for a in anchors)
    W=width(V)
    last=None
    for N in range(86,min(W,108)+1):
        H=Counter()
        good=set()
        for s in range(512):
            i=s.bit_count()
            if not 2<=i<=4:
                continue
            cap=capacities[typ(s,parts)]
            if cap[0]<N:
                H[i]+=1
            if i==4:
                if cap[1]<N:
                    good.add(s)
                if cap[2]<N:
                    good.add(511^s)
        # With <2 missing pairs, h2>=35; if k>=3, h2=36; if
        # k=4, h3=84. Every selected good member certifies an anchor,
        # and a distinct anchor is counted by at most two such members.
        H[2]=max(H[2],35 if k==2 else 36)
        if k==4:
            H[3]=84
        a=(max(0,N-width([b for b in V if b not in good]))+1)//2
        lb=756+63*H[2]+48*H[3]+14*(H[4]+a)-84*N
        row=(H[2],H[3],H[4],a)
        if row!=last or N==min(W,108):
            print("  N=%d lower(h2,h3,h4,anchors)=%s scaled-margin=%d"%(N,row,lb))
        last=row
    print("  rooted width",W)
for k in (2,3,4):
    for j in range(k//2+1):
        print("smallest missing probe size / forbidden trace size",k,j,flush=True)
        root(k,j)
```
