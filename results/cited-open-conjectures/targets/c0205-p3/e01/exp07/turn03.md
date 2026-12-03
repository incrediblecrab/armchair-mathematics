```python
from itertools import combinations
from collections import Counter
import math
import random
import numpy as np

V = tuple(range(8))
E = tuple((u,v) for u in V for v in V if u != v)
bit = {e:1<<i for i,e in enumerate(E)}
outrow = [sum(bit[u,v] for v in V if v!=u) for u in V]
inrow = [sum(bit[v,u] for v in V if v!=u) for u in V]
full = (1<<56)-1
O = (0,1,2)

def cap_constraints(I):
    clauses = set()
    for U in range(1,256):
        A = [u for u in V if U>>u&1]
        B = [v for v in V if not U>>v&1]
        for ports,rev in ((O,False),(I,True)):
            k = 2-sum(u in ports for u in A)
            if k < 0:
                continue
            for cut in combinations(B,k):
                clauses.add(sum(bit[(v,u) if rev else (u,v)]
                                for u in A for v in B if v not in cut))
    keep=[]
    for c in sorted(clauses,key=lambda m:(m.bit_count(),m)):
        if not any(d & c == d for d in keep):
            keep.append(c)
    return np.array(keep,dtype=np.uint64)

def choose_bit(r,m):
    i=r.randrange(m.bit_count())
    while i:
        m &= m-1
        i-=1
    return m & -m

def search(overlap):
    I=tuple(range(overlap))+tuple(range(3,6-overlap))
    r=random.Random(92043+overlap)
    clauses=cap_constraints(I)
    one=np.uint64(1)
    def reduce_mask(m):
        while True:
            hits=clauses & np.uint64(m)
            assert hits.min()!=0
            singles=hits[(hits & (hits-one))==0]
            private=int(np.bitwise_or.reduce(singles,initial=np.uint64(0)))
            bad=m & ~private
            allowed=bad
            for u in V:
                i=(m & inrow[u]).bit_count()+(u in I)
                o=(m & outrow[u]).bit_count()+(u in O)
                assert min(i,o)>=3 and max(i,o)>=4
                if i==3 and o==4:
                    allowed &= ~outrow[u]
                if o==3 and i==4:
                    allowed &= ~inrow[u]
            if not allowed:
                return bad.bit_count(),m
            m ^= choose_bit(r,allowed)

    hist=Counter()
    best=(100,0)
    lower=(2,2,2,3)[overlap]
    for j in range(36000):
        if j%240==0:
            current=reduce_mask(full)
        trial=current[1]
        for t in range(r.choices((1,2,3,5,8,14),(6,7,5,3,2,1))[0]):
            if trial!=full:
                trial |= choose_bit(r,full^trial)
        cand=reduce_mask(trial)
        hist[cand[0]]+=1
        if cand[0]<best[0]:
            best=cand
        temp=0.25+1.1*(1-(j%240)/240)
        if cand[0]<=current[0] or r.random()<math.exp((current[0]-cand[0])/temp):
            current=cand
        if best[0]==lower:
            break

    score,m=best
    cap=[e for e in E if m&bit[e]]
    arcs=cap+[(8+v,8+u) for u,v in cap]+[(u,8+u) for u in O]+[(8+u,u) for u in I]
    g=[0]*16
    h=[0]*16
    for u,v in arcs:
        g[u]|=1<<v
        h[v]|=1<<u
    def reach(g,u,alive):
        seen=q=1<<u
        while q:
            b=q&-q
            new=g[b.bit_length()-1]&alive&~seen
            q=(q^b)|new
            seen|=new
        return seen
    cuts=[65535^sum(1<<u for u in S) for t in range(3)
          for S in combinations(range(16),t)]
    for alive in cuts:
        root=(alive&-alive).bit_length()-1
        assert reach(g,root,alive)==reach(h,root,alive)==alive
    bad=[]
    for u,v in arcs:
        g[u]^=1<<v
        if all(reach(g,u,alive)>>v&1 for alive in cuts
               if alive>>u&1 and alive>>v&1):
            bad.append((u,v))
        g[u]|=1<<v
    assert len(bad)==2*score and all(u//8==v//8 for u,v in bad)
    print("O",O,"I",I,"sample",sum(hist.values()),"cap score histogram",sorted(hist.items()),
          "best cap rows",[sum(1<<v for a,v in cap if a==u) for u in V],
          "exact two-cap deletion sets",len(cuts),"noncritical arcs",bad,flush=True)

for overlap in range(4):
    search(overlap)
```
