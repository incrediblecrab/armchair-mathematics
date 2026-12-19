```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

models = [
    (0,0,8,[0,0,3,7,15,31,1,2,4,8,16,32,8,4128,12292,12292,61456,77828]),
    (0,0,24,[0,0,3,7,15,31,1,2,4,8,16,32,24,4128,12292,12292,53280,77828,77828,520208,602116,2093064]),
    (0,0,56,[0,0,3,7,15,31,1,2,4,8,16,32,56,4112,12292,28716,45060,127008,176132,176132,176132,176132,4190216]),
    (1,0,8,[0,1,3,7,15,31,1,2,4,8,16,32,8,4098,12292,28676,61441,110596]),
    (1,0,24,[0,1,3,7,15,31,1,2,4,8,16,32,24,4112,12292,28674,61444,45060,192516,454660,1044481,1617924,4108292,8384513,8384513,33419268]),
    (1,0,56,[0,1,3,7,15,31,1,2,4,8,16,32,56,4146,12340,28716,61468,127018,258074,520230,1044502,2093070,4190257,8384553,16773145,33550373,67104789,134213645]),
    (1,32767,2016,[0,1,3,7,15,31,1,66,196,456,976,2016,2016,7120,15816,31696,64464,64968,162768]),
    (1,32767,4040,[0,1,3,7,15,31,1,66,196,456,976,2016,4040,6112,15312,32200,63456,63456]),
    (1,32767,4056,[0,1,3,7,15,31,1,66,196,456,976,2016,4056,6112,15312,32200,63456,128992,130504,325600,325600]),
    (1,32767,4088,[0,1,3,7,15,31,1,66,196,456,976,2016,4088,6112,15312,32200,64464,128992,63456,64464])
]
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def vertices(t): return sum(1<<i for i in t)
def decode(ms):
    g=ms.copy()
    for i,m in enumerate(ms):
        assert 0<=m<1<<i
        for j in bits(m): g[j]|=1<<i
    return g

def path_count(g):
    # Independent subset test: five edges and degrees 1,1,2,2,2,2
    # are not enough (P2 + C4 also qualifies); require connectedness.
    h=0
    for t in combinations(range(len(g)),6):
        s=vertices(t)
        if sorted((g[u]&s).bit_count() for u in t)!=[1,1,2,2,2,2]: continue
        reached=1<<t[0]
        while True:
            nxt=reached
            for u in bits(reached): nxt|=g[u]&s
            if nxt==reached: break
            reached=nxt
        h+=reached==s
    return h
def solve(g,k):
    # Ordered cop tuples; one coordinate at a time takes the intersection
    # over that cop's legal destinations. This equals a single intersection
    # over their full Cartesian product, without quotienting symmetries.
    n=len(g); allv=(1<<n)-1
    near=[m|1<<u for u,m in enumerate(g)]
    nb=[list(bits(m)) for m in near]
    C=list(product(range(n),repeat=k))
    def code(c):
        q=0
        for u in c: q=n*q+u
        return q
    unique=[code(c) for c in combinations_with_replacement(range(n),k)]
    @lru_cache(None)
    def N(s):
        v=0
        for u in bits(s): v|=near[u]
        return v
    T=[allv^N(vertices(set(c))) for c in C]
    hist=[sum(T[j].bit_count() for j in unique)]
    while True:
        Y=[N(s) for s in T]
        stride=1
        for axis in reversed(range(k)):
            Z=[]
            for j,c in enumerate(C):
                u=c[axis]; base=j-u*stride; val=allv
                for v in nb[u]: val &=Y[base+v*stride]
                Z.append(val)
            Y=Z; stride*=n
        Y=[a&b for a,b in zip(T,Y)]
        if Y==T: break
        T=Y; hist.append(sum(T[j].bit_count() for j in unique))
    return hist,sum(bool(T[j]) for j in unique),len(unique)

def parameters(g):
    n=len(g); allv=(1<<n)-1; near=[m|1<<i for i,m in enumerate(g)]
    def dominates(t):
        y=0
        for u in t: y|=near[u]
        return y==allv
    def biclique(t):
        s=vertices(t); reach=1<<t[0]
        while True:
            y=reach
            for u in bits(reach): y|=s&~near[u]
            if y==reach: return y!=s
            reach=y
    gamma=None; mb=None
    for k in range(1,7):
        for t in combinations(range(n),k):
            if dominates(t):
                if gamma is None: gamma=t
                if biclique(t):
                    mb=t; break
        if mb is not None: break
    classes=[[v for v in range(6,n) if g[v]&63==1<<i] for i in range(6)]
    mx=max(sum((g[i]>>j)&1 for i,j in combinations(p,2)) for p in product(*classes))
    return gamma,mb,mx

def switches(g):
    n=len(g); allv=(1<<n)-1
    close=[m|1<<i for i,m in enumerate(g)]
    C=[(0,1,i) for i in range(2,6)]
    D=[(a,i,j) for a in (0,1) for i,j in combinations(range(2,6),2)]
    def safe(c):
        u,v,w=c
        return allv&~(close[u]|close[v]|close[w])
    reverse={}
    for v in range(n):
        opt=[close[v]&safe(c) for c in C]
        if all(opt): reverse[v]=tuple(next(bits(x)) for x in opt)
    r=12
    assert safe(C[0])>>r&1
    t={}
    for d in D:
        opt=close[r]&safe(d)&vertices(reverse)
        if not opt: continue
        v=next(bits(opt))
        t[d]=(v,reverse[v])
    return t

counts=Counter()
for a,w,r,ms in models:
    g=decode(ms); n=len(g)
    p=path_count(g); assert p==0
    gamma,mb,mx=parameters(g)
    assert all(g[v]&63 for v in range(6,n))
    tree=switches(g)
    assert len(tree)==12
    results=[solve(g,k) for k in (1,2,3)]
    c=next(k for k,(_,alive,total) in enumerate(results,1) if alive<total)
    assert results[2][1]==0
    counts[(len(mb),c)]+=1
    print("a,w,root",a,w,r,"n,edges,P6",n,sum(x.bit_count() for x in g)//2,p,
          "domination/minimum biclique witnesses",gamma,mb,
          "maximum private edges",mx,"destinations with all four returns",len(tree),
          "cop number",c,"T3 history",results[2][0],flush=True)
    if (a,w,r)==(0,0,8):
        print("explicit simultaneous tree (D -> reply, then replies to C_2,...,C_5)",tree)
        print("fixed-point audits k=1,2,3",results)
print("counts by (minimum biclique order,cop number)",dict(counts))
```
