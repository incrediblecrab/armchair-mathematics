```python
from itertools import combinations, product, islice
from functools import reduce
from operator import or_
from collections import Counter
import random, time
from pysat.solvers import Solver

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

def paths(A):
    def go(p,used,blocked):
        if len(p)==6:
            if p[0]<p[-1]:yield p
            return
        v=p[-1]
        for w in bits(A[v]&~(used|blocked)):
            yield from go(p+(w,),used|1<<w,blocked|A[v])
    for v in range(len(A)):yield from go((v,),1<<v,0)

def cores(h):
    full=(1<<h)-1
    base=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    opts={m:[(s,e) for s,e in product(range(2),repeat=2)
             if next(paths(add(base,m|((1<<(1-s)|e<<s)<<h))),None) is None]
          for m in range(1,full)}
    ds=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(full+1))
        for d in range(h) for s in (-1,1)]
    for c in combinations([m for m in opts if opts[m]],3):
        if reduce(or_,c)!=full or any(x|y==full for x,y in combinations(c,2)):continue
        if any(tuple(sorted(p[m] for m in c))<c for p in ds):continue
        ps={tuple(c.index(p[m]) for m in c) for p in ds if {p[m] for m in c}==set(c)}
        for ass in product(*(opts[m] for m in c)):
            sym=[(tuple((ass[i][0]^sw,ass[i][1]) for i in p),p) for p in ps for sw in (0,1)]
            if min(t for t,p in sym)!=ass:continue
            autos=[p for t,p in sym if t==ass]
            opt=[(i,j) for i,j in combinations(range(3),2) if ass[i][0]==ass[j][0]]
            for ee in range(1<<len(opt)):
                E={v for k,v in enumerate(opt) if ee>>k&1}
                if any(sum(1<<opt.index(tuple(sorted((p[i],p[j])))) for i,j in E)<ee
                       for p in autos):continue
                A=base
                for j,(s,e) in enumerate(ass):
                    m=c[j]|((1<<(1-s)|e<<s)<<h)
                    A=add(A,m|sum(1<<(h+2+i) for i in range(j)
                                  if ass[i][0]!=s or (i,j) in E))
                if next(paths(A),None) is None:
                    yield (c,ass,ee),A,(0,1)+tuple(s for s,e in ass)

def zero_extension(h,key,A,side,ds,timeout):
    # r misses the entire core. Name its biclique neighbor d. Each named
    # member of a nonsingleton side needs a private neighbor. These may
    # be assumed distinct from the hole: clone an existing witness if
    # necessary. An induced P6 has no pair of twins.
    d=len(A); r=d+1
    side=side+(ds,)
    need=[i+h for i,s in enumerate(side[:-1]) if side.count(s)>1]
    n=d+2+len(need)
    ix={uv:k for k,uv in enumerate(combinations(range(n),2),1)}
    def edge(i,j):return ix[min(i,j),max(i,j)]
    fixed={}
    def fix(i,j,b):
        x=edge(i,j)
        assert x not in fixed or fixed[x]==bool(b)
        fixed[x]=bool(b)
    for i,j in combinations(range(d),2):fix(i,j,A[i]>>j&1)
    for i in range(d):fix(r,i,0)
    fix(r,d,1)
    for i,t in enumerate(side[:-1],h):
        if t!=ds:fix(i,d,1)
    for w,u in enumerate(need,r+1):
        for i in range(h,d+1):fix(w,i,i==u)
    clauses=[[x if b else -x] for x,b in fixed.items()]
    for m in key[0]:
        clauses.append([-edge(i,d) for i in range(h) if not m>>i&1])
    rounds=0
    start=time.monotonic()
    with Solver(name='cadical195',bootstrap_with=clauses) as sat:
        while time.monotonic()-start<timeout:
            if not sat.solve():return "impossible",rounds,None
            rounds+=1
            pos={x for x in sat.get_model() if x>0}
            X=[0]*n
            for (i,j),x in ix.items():
                if x in pos:X[i]|=1<<j;X[j]|=1<<i
            bad=set()
            for p in islice(paths(X),300):
                clause=[]
                for i,j in combinations(range(6),2):
                    x=edge(p[i],p[j])
                    if x not in fixed:clause.append(-x if j==i+1 else x)
                bad.add(tuple(sorted(clause)))
            if not bad:
                B=sum(1<<i for i in range(h,d+1))
                assert all(X[i]&B for i in range(n))
                assert all((X[w]&B)==1<<u for w,u in enumerate(need,r+1))
                assert X[r]&((1<<d)-1)==0 and X[r]&B==1<<d
                assert all((X[i]|X[j])&((1<<h)-1)!=(1<<h)-1
                           for i,j in combinations(range(h,d+1),2))
                return "realized",rounds,tuple(X)
            for cl in bad:sat.add_clause(cl)
    return "budget",rounds,None

def copfixed(A,k):
    import numpy as np
    n=len(A);full=(1<<n)-1
    D=np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint64)
    W=np.full((n,)*k,full,dtype=np.uint64)
    mesh=np.indices(W.shape)
    keep=np.ones(W.shape,dtype=bool)
    moves=[list(bits(int(d))) for d in D]
    for i in range(k):
        shp=[1]*k;shp[i]=n
        W &= ~D.reshape(shp)
        if i:keep &= mesh[i-1]<=mesh[i]
    hist=[]
    while True:
        counts=Counter(map(int,W[keep]))
        hist.append((sum(x.bit_count()*a for x,a in counts.items()),counts[0]))
        P=np.zeros_like(W)
        for i in range(n):
            P|=np.where((W>>np.uint64(i))&np.uint64(1),D[i],np.uint64(0))
        for axis in range(k):
            V=np.empty_like(P)
            for i,ns in enumerate(moves):
                sl=[slice(None)]*k;sl[axis]=i
                V[tuple(sl)]=np.bitwise_and.reduce(np.take(P,ns,axis=axis),axis=axis)
            P=V
        V=W&P
        if np.array_equal(V,W):return hist
        W=V

best=None
for h,budget in ((4,55),(5,70),(6,100)):
    rows=list(cores(h))
    assert len(rows)=={4:81,5:126,6:720}[h]
    random.Random(331+h).shuffle(rows)
    hist=Counter();examples={}
    start=time.monotonic()
    for j,(key,A,side) in enumerate(rows):
        statuses=[];model=None
        for ds in (0,1):
            st,rounds,X=zero_extension(h,key,A,side,ds,3)
            statuses.append(st)
            if X is not None:model=(ds,X)
        hist[tuple(sorted(statuses))]+=1
        examples.setdefault(tuple(sorted(statuses)),key)
        if model:
            ds,X=model
            two=copfixed(X,2)
            score=(two[-1][1]==0,-two[0][1],len(two))
            if best is None or score>best[0]:best=(score,h,key,ds,X,two)
        if time.monotonic()-start>budget:break
    print("C",h,"minimum three-connector cover; status pair for both sides of zero's dominator:",
          dict(hist),"finished",j+1,"of",len(rows),"examples",examples,
          "seconds",round(time.monotonic()-start,1),flush=True)
if best:
    _,h,key,ds,X,two=best
    print("strongest finite realized zero: C",h,key,"dominator side",ds,
          "open adjacency masks",X,"induced P6 count",sum(1 for _ in paths(X)),
          "two-cop (safe states, winning starts)",two,"three-cop",copfixed(X,3),flush=True)
```
