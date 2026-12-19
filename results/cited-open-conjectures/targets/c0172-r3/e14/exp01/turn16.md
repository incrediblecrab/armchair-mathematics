```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from random import Random
import numpy as np
from pysat.solvers import Solver

def disk(k,cells,runs):
    N=[set() for _ in range(k)]
    def edge(v,w):
        assert v!=w
        N[v].add(w);N[w].add(v)
    def hub():
        N.append(set())
        return len(N)-1
    pairs=[]
    for cyc,kind in cells:
        for i,v in enumerate(cyc):edge(v,cyc[i-1])
        if kind=="single":
            x=hub()
            for v in cyc:edge(v,x)
        elif kind!="empty":
            i,j=kind
            x,y=hub(),hub()
            edge(x,y)
            for v in cyc[i:j+1]:edge(x,v)
            for v in cyc[j:]+cyc[:i+1]:edge(y,v)
            assert N[x]&N[y]=={cyc[i],cyc[j]}
            pairs.append((x,y,cyc[i],cyc[j]))
    h=len(N);m=sum(runs)
    assert len(runs)==k and m>=4 and max(runs)<m
    N.extend(set() for _ in range(m))
    for j in range(m):edge(h+j,h+(j+1)%m)
    pos=0
    for v,n in enumerate(runs):
        for j in range(n+1):edge(v,h+(pos+j)%m)
        pos+=n
    assert min(map(len,N))>=3 and sum(map(len,N))//2==3*len(N)-3-m
    tri=sum(len(N[v]&N[w]) for v in range(len(N)) for w in N[v] if w>v)//3
    return N,k,h,m,runs,pairs,tri-(2*len(N)-2-m)

def mask(it):
    v=0
    for c in it:v|=1<<c
    return v

def pinned_count(G,f):
    N,k,h,m,runs,pairs,extra=G
    fixed=[mask(f[w] for w in N[v] if w<h) for v in range(h+m)]
    if any(fixed[v].bit_count()<min(3,len(N[v])) for v in range(k,h)):return 0
    @lru_cache(None)
    def run(v,pos,left,last,first,tail):
        if v==k:return int((left,last)==(tail,first))
        @lru_cache(None)
        def advance(j,prev,c,supply):
            if j==runs[v]:
                if supply.bit_count()<min(3,len(N[v])):return 0
                return run(v+1,pos+j,prev,c,first,tail)
            at=pos+j
            if at==m-1 and c!=tail:return 0
            return sum(advance(j+1,c,t,supply|1<<t)
                       for t in ((first,) if at==m-1 else range(4))
                       if (fixed[h+at]|1<<prev|1<<t).bit_count()>=min(3,len(N[h+at])))
        return advance(0,left,last,fixed[v]|1<<last)
    return sum(run(0,0,t,c,c,t) for t,c in product(range(4),repeat=2))

def cnf(G):
    N=G[0]
    def var(v,c):return 4*v+c+1
    result=[]
    for v,ne in enumerate(N):
        result.append([var(v,c) for c in range(4)])
        for c,d in combinations(range(4),2):result.append([-var(v,c),-var(v,d)])
        for bad in combinations(range(4),min(3,len(ne))-1):
            result.append([var(w,c) for w in ne for c in range(4) if c not in bad])
    return result

def rgs(f,n):
    if len(f)==n:yield f;return
    for c in range(min(4,max(f,default=-1)+2)):yield from rgs(f+(c,),n)

def all_counts(G):
    N,k,h,m,runs,pairs,extra=G
    rim=np.array(list(product(range(4),repeat=m)),dtype=np.uint8)
    hist=Counter();checks=0;positives=0
    for f in rgs((),h):
        cnt=pinned_count(G,f)
        ok=np.ones(len(rim),dtype=bool)
        for U in N:
            s=np.full(len(rim),mask(f[w] for w in U if w<h),dtype=np.uint8)
            for w in U:
                if w>=h:s|=np.left_shift(np.uint8(1),rim[:,w-h])
            s=s&(s-1)
            ok&=(s&(s-1))!=0
        assert cnt==int(ok.sum()),(f,cnt,int(ok.sum()))
        checks+=1;positives+=cnt>0
        x,y,p,q=pairs[0]
        hist[f[x]==f[y]]+=cnt*(1,4,12,24,24)[1+max(f)]
    return checks,positives,dict(hist)

cell=[([0,1,2,3],(0,2))]
print("discarded run (0,1,0,3): nonfacial triangles =",
      disk(4,cell,(0,1,0,3))[-1])
for runs in [(0,2,0,2),(1,1,1,1),(3,0,2,1),(1,2,1,3)]:
    G=disk(4,cell,runs)
    assert G[-1]==0,(runs,G[-1])
    print("runs, core orbits, extendible, labeled counts by hubs equal:",
          runs,all_counts(G),flush=True)

rng=Random(17041)
cases=[
    (6,[([0,1,2,3],(0,2)),([3,4,5,0],(0,2))],(0,2,2,1,3,2)),
    (8,[([0,1,2,3,4],(1,3)),([4,5,6,7,0],(1,4))],(1,0,2,2,0,3,1,2)),
    (9,[([0,1,2,3],(0,2)),([3,4,5,6,0],"single"),([6,7,8,0],(1,3))],(1,1,1,1,1,1,1,1,1)),
    (10,[([0,1,2,3],(0,2)),([0,3,4],"empty"),([0,4,5,6],(1,3)),([6,7,8,9,0],(0,3))],(1,1,1,1,1,1,1,1,1,1))]
for k,cells,runs in cases:
    G=disk(k,cells,runs);N,_,h,m,_,pairs,extra=G
    assert extra==0
    with Solver(name='g4',bootstrap_with=cnf(G)) as so:
        assert so.solve()
        model=set(so.get_model())
        z=tuple(next(c for c in range(4) if 4*v+c+1 in model) for v in range(len(N)))
        seen=tuple(len({z[w] for w in ne}) for ne in N)
        assert all(t>=min(3,len(ne)) for t,ne in zip(seen,N))
        F={z[:h]}
        for v in range(h):
            for c in range(4):F.add(z[:v]+(c,)+z[v+1:h])
        for _ in range(180):
            p=rng.choice((0.2,0.5,1.0))
            F.add(tuple(rng.randrange(4) if rng.random()<p else c for c in z[:h]))
        hist=Counter()
        for f in sorted(F):
            cnt=pinned_count(G,f)
            sat=so.solve(assumptions=[4*v+c+1 for v,c in enumerate(f)])
            assert sat==bool(cnt)
            hist[sat]+=1
        print("mixed disk",len(N),"hidden edges",len(pairs),"pinned SAT agreement",dict(hist),
              "map",''.join(map(str,z)),"open-neighborhood histogram",dict(Counter(seen)),flush=True)
```
