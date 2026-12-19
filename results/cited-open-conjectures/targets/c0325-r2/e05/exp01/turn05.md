```python
from itertools import product
from functools import reduce
from math import gcd
from collections import Counter
import numpy as np

# Direct check of the first polynomial-matching nonlattice hit, without
# using the sector-signature lattice algorithm. Twist g(x,y)=(x+y,x-y).
def forms(p):
    x,y,z,w,Z,W=p
    def priv(a,b,c,d):
        return (d,b-d,b+d,a-d, c-d,c,c+d,b-c)
    return (x,y,x-y,x+y)+priv(x,y,z,w)+priv(x+y,x-y,Z,W)

N=list(zip(*(forms(tuple(int(i==j) for j in range(6))) for i in range(6))))
blocks=[(0,),(1,2,3),tuple(range(4,8)),tuple(range(8,12)),
        tuple(range(12,16)),tuple(range(16,20))]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(v):
    d=reduce(gcd,v,0)
    if not d: return (0,)*6
    if next(x for x in v if x)<0: d=-d
    return tuple(x//d for x in v)
def project(q,v):
    a=dot(v,v); b=dot(q,v)
    return prim(tuple(a*x-b*y for x,y in zip(q,v)))
def rank(vs):
    qs=list(vs); r=0
    while any(any(q) for q in qs):
        v=next(q for q in qs if any(q))
        qs=[project(q,v) for q in qs]
        r+=1
    return r
trans=Counter(rank([N[i] for i in t]) for t in product(*blocks))
bm=[sum(1<<i for i in b) for b in blocks]
cur={0:list(map(prim,N))}; flats=[]; nonsingle=[]
for r in range(7):
    flats.append(len(cur)); nxt={}
    for m,rs in cur.items():
        if m and not any((m&b).bit_count()==1 for b in bm): nonsingle.append(m)
        classes={}
        for i,v in enumerate(rs):
            if any(v): classes[v]=classes.get(v,0)|(1<<i)
        for v,f in classes.items():
            n=m|f
            if n not in nxt: nxt[n]=[project(q,v) for q in rs]
    cur=nxt
assert not cur and not nonsingle and trans=={6:768}
print("transversal rank histogram",dict(trans),"flats by rank",flats,
      "nonempty flats failing singleton",len(nonsingle),flush=True)

# The w-thresholds are 0, y, -y, x. Between successive thresholds the
# z-thresholds 0, w, -w, y are distinct and in a constant order.
U=[(16,8),(8,16),(-8,16),(-16,8),(-16,-8),(-8,-16),(8,-16),(16,-8)]
def levels(v):
    a=sorted(v)
    assert len(set(a))==4
    return [a[0]-8]+[(i+j)//2 for i,j in zip(a,a[1:])]+[a[-1]+8]
def private(x,y):
    return [(z,w) for w in levels([0,y,-y,x]) for z in levels([0,w,-w,y])]
points={}
for x,y in U:
    for (z,w),(Z,W) in product(private(x,y),private(x+y,x-y)):
        p=(x,y,z,w,Z,W)
        v=forms(p); assert all(v)
        m=sum(1<<i for i,t in enumerate(v) if t>0)
        assert m not in points
        points[m]=p
assert len(points)==5000
X=np.array(sorted(points),dtype=np.int32)
E=(1<<20)-1
pc=np.array([i.bit_count() for i in range(E+1)],dtype=np.uint8)
P=np.array([1],dtype=np.int64)
for b in blocks: P=np.convolve(P,np.ones(len(b)+1,dtype=np.int64))
matching=[int(h) for h in X if (int(h)&1) and np.array_equal(np.bincount(pc[X^h],minlength=21),P)]
print("regions",len(X),"target",P.tolist(),"matches among 2500 antipodal base pairs",len(matching),flush=True)

def direct(h):
    Y=X^h
    ok=np.zeros(E+1,dtype=bool); ok[Y]=True
    # OR convolution gives multiplicities of all pair unions.
    counts=ok.astype(np.int32)
    for j in range(20):
        q=counts.reshape(-1,2,1<<j); q[:,1]+=q[:,0]
    counts*=counts
    for j in range(20):
        q=counts.reshape(-1,2,1<<j); q[:,1]-=q[:,0]
    assert int(counts.sum())==len(X)**2 and counts.min()>=0
    J=np.full(E+1,E,dtype=np.int32); J[Y]=Y
    for j in range(20):
        q=J.reshape(-1,2,1<<j); q[:,0]&=q[:,1]
    bad=np.flatnonzero((counts>0)&~ok[J])
    n=int(np.count_nonzero(counts))
    if not len(bad): return n,0,None
    u=min(map(int,bad),key=lambda q:(q.bit_count(),q))
    operands=list(map(int,Y[(Y&u)==Y]))
    a,b=next((a,b) for a in operands for b in operands if a|b==u)
    ub=sorted(map(int,Y[(Y&u)==u]),key=lambda q:(q.bit_count(),q))
    mins=[]
    for q in ub:
        if not any((p&q)==p for p in mins): mins.append(q)
    j=reduce(int.__and__,ub)
    assert j==int(J[u]) and not ok[j] and len(mins)>=2
    return n,len(bad),(a,b,u,len(ub),j,mins)

good=bad=None
for h in sorted(matching,key=lambda h:((h&15)!=15,h)):
    n,k,w=direct(h)
    if k and bad is None:
        bad=(points[h],h,n,k,w)
        print("bad: base point, positive mask, distinct unions, failed unions, "
              "(operands, union, number of uppers, intersection, minimal uppers)",bad,flush=True)
    if not k and good is None:
        good=(points[h],h,n,k)
        print("good: base point, positive mask, distinct unions, failed unions",good,flush=True)
    if good and bad: break
assert good and bad
```
