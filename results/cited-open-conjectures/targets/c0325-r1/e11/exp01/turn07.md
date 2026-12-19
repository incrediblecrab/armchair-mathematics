```python
from itertools import combinations, product
from functools import reduce
from math import gcd, prod
from collections import Counter
import numpy as np

reps=[(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,4,6),(0,2,4,5),(1,2,3,4)]
examples=[
 [[0],[1,2,3,7,10,13,14],[4,5,6,11,12],[8,9,15,18,19]],
 [[0],[1,2,10,23,24],[3,11,12,25,28],[13,14,15,26,29,30,31]],
 [[0],[1,2,3,7,13,16,17],[4,5,6,14,15],[8,9,12,18,22,23]],
 [[0],[1,2,7,15,16],[3,8,9,17],[11,12,14,21,26,27]],
 [[0],[1,2,3,10,18,22,23],[4,5,7,19,20],[11,12,13,17,24,26,27,28,29]],
 [[0],[1,2,3,6,7],[4,5,8],[17,18,19,20,21,22,23]]
]
edges=[(0,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7)]
adj=[[v for u,v in edges if u==i]+[u for u,v in edges if v==i] for i in range(8)]
todo=[tuple(int(i==j) for i in range(8)) for j in range(8)]
roots=set(todo)
while todo:
    a=todo.pop()
    for i,nb in enumerate(adj):
        b=a[:i]+(sum(a[j] for j in nb)-a[i],)+a[i+1:]
        if b not in roots:
            roots.add(b)
            todo.append(b)
assert len(roots)==240

def prim(v):
    v=tuple(map(int,v))
    g=reduce(gcd,v,0)
    if not g: return ()
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def cross(a,b,c):
    return tuple((-1)**i*det3(*(v[:i]+v[i+1:] for v in (a,b,c))) for i in range(4))

def host(J):
    F=sorted({prim(a[i] for i in range(8) if i not in J) for a in roots}-{()})
    L={}
    for i,j in combinations(range(len(F)),2):
        a,b=F[i],F[j]
        key=prim(a[k]*b[l]-a[l]*b[k] for k,l in combinations(range(4),2))
        L[key]=L.get(key,0)|(1<<i)|(1<<j)
    rays=sorted({prim(cross(*abc)) for abc in combinations(F,3)}-{()})
    rays+= [tuple(-x for x in v) for v in rays]
    dots=np.array(F,dtype=np.int64)@np.array(rays,dtype=np.int64).T
    P=[sum(1<<int(i) for i in np.flatnonzero(col==0)) for col in dots.T[:len(rays)//2]]
    cells=[(0,(1<<len(rays))-1)]
    for i,row in enumerate(dots):
        plus=sum(1<<int(j) for j in np.flatnonzero(row>0))
        minus=sum(1<<int(j) for j in np.flatnonzero(row<0))
        nxt=[]
        for mask,rr in cells:
            if rr&plus: nxt.append((mask,rr&~minus))
            if rr&minus: nxt.append((mask|(1<<i),rr&~plus))
        cells=nxt
    return F,list(L.values()),P,[m for m,_ in cells]

def lattice(R,b,check_all=False):
    # Index regions by a linear extension; up[i] is the exact inclusive
    # upper set of i. Adjacent one-bit increases generate inclusion:
    # a generic segment between comparable regions crosses only the difference.
    M=sorted((r^b for r in R),key=lambda m:(m.bit_count(),m))
    ix={m:i for i,m in enumerate(M)}
    up=[0]*len(M)
    for i in range(len(M)-1,-1,-1):
        m=M[i]
        covers=[]
        todo=M[-1]^m
        while todo:
            bit=todo&-todo
            todo^=bit
            j=ix.get(m|bit)
            if j is not None: covers.append(j)
        u=1<<i
        for j in covers: u|=up[j]
        up[i]=u
        for j,k in combinations(covers,2):
            common=up[j]&up[k]
            first=(common&-common).bit_length()-1
            if first<0 or up[first]!=common:
                return False
    # Checking pairs of covers suffices: by downward induction, two
    # elements above x either share a cover of x below them, or lie
    # above distinct covers s,t. Every common upper bound then contains
    # s∨t, so join the first element with s∨t above s, then with the
    # second above t. The bottom and top turn this into a lattice.
    assert up[0]==(1<<len(M))-1
    if check_all:
        for i,m in enumerate(M):
            assert up[i]==sum(1<<j for j,v in enumerate(M) if m&v==m)
        for i,j in combinations(range(len(M)),2):
            common=up[i]&up[j]
            first=(common&-common).bit_length()-1
            assert first>=0 and up[first]==common
    return True

for k,(J,B) in enumerate(zip(reps,examples)):
    F,L,P,hostR=host(J)
    block=[sum(1<<i for i in g) for g in B]
    keep=sum(block)
    n=keep.bit_count()
    assert n==sum(map(len,B))
    assert all(sum(a*b for a,b in zip(cross(F[i],F[j],F[l]),F[m]))!=0
               for i,j,l,m in product(*B))
    for h in L+P+[(1<<len(F))-1]:
        counts=[(h&v).bit_count() for v in block]
        assert not any(counts) or 1 in counts
    R=sorted({m&keep for m in hostR})
    target=[1]
    for g in B:
        out=[0]*(len(target)+len(g))
        for i,a in enumerate(target):
            for j in range(len(g)+1): out[i+j]+=a
        target=out
    assert len(R)==sum(target)==prod(1+len(g) for g in B)
    wallhist=Counter()
    four=matching=good=0
    firstgood=None
    for b in R:
        if b>(keep^b): continue
        hist=[0]*(n+1)
        for r in R: hist[(b^r).bit_count()]+=1
        wallhist[hist[1]]+=2
        if hist[1]!=4: continue
        four+=2
        if hist!=target: continue
        matching+=2
        if lattice(R,b):
            good+=2
            if firstgood is None:
                assert lattice(R,b,check_all=True)
                firstgood=b
    assert sum(wallhist.values())==len(R)
    print("host",k,"parts",list(map(len,B)),"transversals",prod(map(len,B)),
          "regions",len(R),"walls",dict(sorted(wallhist.items())),"4-wall",four,
          "polynomial-match",matching,"both",good,"first-good-negative-host-mask",firstgood,
          "histogram",target,flush=True)
```

