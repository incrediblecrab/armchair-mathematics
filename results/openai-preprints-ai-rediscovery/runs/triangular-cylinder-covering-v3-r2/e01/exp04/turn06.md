```python
from itertools import product, permutations, combinations
from functools import reduce
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt
from time import monotonic
import numpy as np

# Eliminate the direction net at mesh n=2. Use integral facet vectors
# both to compute convex-cluster minima and to bound entire cones of axes.
cells=[]
for p in product(range(2),repeat=3):
    for perm in permutations(range(3)):
        v=list(p); vs=[tuple(v)]
        for j in perm:
            v[j]+=1; vs.append(tuple(v))
        if all(a<=b<=c for a,b,c in vs):
            cells.append(tuple((2-b,2-a+b-c,c-a) for a,b,c in vs))
C=len(cells); U=(1<<C)-1
def primitive(v):
    g=reduce(gcd,map(abs,v))
    return tuple(int(t)//g for t in v) if g else tuple(map(int,v))
def hull(pts):
    pts=sorted(set(pts))
    def half(it):
        out=[]
        for p in it:
            while len(out)>1:
                a,b=out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                out.pop()
            out.append(p)
        return out
    return half(pts)[:-1]+half(reversed(pts))[:-1]

def facets(vs):
    planes=set()
    for a,b,c in combinations(vs,3):
        N=np.cross(b-a,c-a)
        if not N.any(): continue
        ev=(vs-a)@N
        if ev.min()<0 and ev.max()>0: continue
        N=primitive(N if ev.max()==0 else -N)
        planes.add((N,int(a@N)))
    normals=[]; vol6=0
    for N,h in planes:
        face=vs[vs@N==h]
        k=max(range(3),key=lambda j:abs(N[j]))
        chart={tuple(np.delete(v,k)):v for v in face}
        P=[chart[x] for x in hull(chart)]
        W=sum(np.cross(b-P[0],c-P[0]) for b,c in zip(P[1:-1],P[2:]))
        if W@N<0: W=-W
        vol6+=int((P[0]-vs[0])@W)
        normals.append(W)
    return vol6,np.array(normals)

clusters=[]; vertices=[]; normals=[]
for s in range(1,U+1):
    vs=np.array(sorted({v for i,t in enumerate(cells) if s>>i&1 for v in t}))
    vol6,N=facets(vs)
    assert vol6>=2*s.bit_count()
    if vol6==2*s.bit_count():
        clusters.append(s); vertices.append(vs); normals.append(N)

# On each facet-sign cone, brightness numerator is linear. Therefore its
# minimum divided by norm occurs on an extreme ray, a cross of two facets.
single=[0]*(U+1); L=10**10
for s,N in zip(clusters,normals):
    rays=[d for a,b in combinations(N,2) if (d:=np.cross(a,b)).any()]
    r=min(F(2*int(np.abs(N@d).sum())**2,int(d@d)) for d in rays)
    single[s]=isqrt((r.numerator*L**2)//r.denominator)
for s in range(1,U+1):
    single[s]=max([single[s]]+[single[s^(1<<j)] for j in range(C) if s>>j&1])
dp=[0]*(U+1)
for s in range(1,U+1):
    t=s; x=10**30
    while t:
        x=min(x,single[t]+dp[s^t]); t=(t-1)&s
    dp[s]=x
print("all-axis assignment lower bound / half-shadow, convex clusters only:",
      F(dp[U],8*L),flush=True)

# For each disjoint cluster pair store valid oriented separating normals.
# Opposite weak dot-product signs imply a nonzero separating normal
# perpendicular to d: the cone of separators is pointed.
pairid={}; generators=[]; starts=[]
for i,V in enumerate(vertices):
    for j in range(i):
        if clusters[i]&clusters[j]: continue
        dif=np.unique((V[:,None,:]-vertices[j][None,:,:]).reshape(-1,3),axis=0)
        G=set()
        for k,r in enumerate(dif):
            A=np.cross(r,dif[:k])
            ev=A@dif.T
            for sign in (-1,1):
                G.update(primitive(sign*x) for x in A[(sign*ev).min(axis=1)>=0] if x.any())
        assert G
        pairid[j,i]=len(starts); starts.append(len(generators)); generators.extend(G)
G=np.array(generators); starts=np.array(starts)

# Enumerate all packings of disjoint clusters. For a common conic region,
# only count a packing if every cluster pair stays projection-disjoint.
members=[]; unions=[]; pairlists=[]
def packs(P,s,E):
    if P:
        members.append(P); unions.append(s); pairlists.append(E)
    for i in range(P[-1]+1 if P else 0,len(clusters)):
        if not clusters[i]&s:
            packs(P+[i],clusters[i]|s,E+[pairid[j,i] for j in P])
packs([],0,[])
A=np.zeros((len(unions),len(clusters)),dtype=np.int64)
E=np.full((len(unions),max(map(len,pairlists))),len(starts),dtype=int)
for i,(P,B) in enumerate(zip(members,pairlists)):
    A[i,P]=1; E[i,:len(B)]=B
unions=np.array(unions)
N=np.concatenate(normals); ns=np.cumsum([0]+list(map(len,normals[:-1])))
card=np.array([s.bit_count() for s in range(U+1)])
squares=np.arange(9)**2
def failing(V):
    D=(V*V).sum(axis=1)
    dots=G@V.T
    valid=np.logical_or.reduceat(np.all(dots<=0,axis=1),starts) & \
          np.logical_or.reduceat(np.all(dots>=0,axis=1),starts)
    ok=np.r_[valid,True][E].all(axis=1)
    # Choose the sign of each facet at the center. The resulting linear
    # form minorizes its absolute dot product everywhere. A lower norm
    # bound at all three rays extends by the triangle inequality.
    linear=np.add.reduceat((N@V.T)*np.sign(N@V.sum(axis=0))[:,None],ns,axis=0)
    W=A[ok]@linear
    g=np.min(2*np.maximum(W,0)**2//D,axis=1)
    b=np.zeros(U+1,dtype=int)
    np.maximum.at(b,unions[ok],np.searchsorted(squares,g,side="right")-1)
    for i in range(C):
        B=b.reshape(-1,2,1<<i)
        B[:,1,:]=np.maximum(B[:,1,:],B[:,0,:])
    return np.flatnonzero(b<card)

# Projective charts with dominant coordinate +1. Subdivision keeps the
# three representatives on the same affine chart plane, using integers.
todo=[]
for j in range(3):
    for a,b in product([-1,1],repeat=2):
        def ray(s,t):
            r=[0]*3; r[j]=1; r[(j+1)%3]=s; r[(j+2)%3]=t
            return r
        for p in [(a,0),(0,b)]:
            todo.append((0,np.array([ray(0,0),ray(*p),ray(a,b)])))
passed=Counter(); stopped=Counter(); first=None; tm=monotonic()
while todo and monotonic()-tm<190:
    depth,V=todo.pop()
    bad=failing(V)
    if not len(bad):
        passed[depth]+=1; continue
    if depth==7:
        stopped.update(map(int,bad))
        if first is None: first=V.tolist(),bad.tolist()
        continue
    a,b,c=V
    X,Y,Z=a+b,b+c,c+a
    todo.extend((depth+1,np.array(v)) for v in
                [(2*a,X,Z),(X,2*b,Y),(Z,Y,2*c),(X,Y,Z)])
print("clusters, packings:",len(clusters),len(unions))
print("certified triangles by depth:",dict(sorted(passed.items())))
print("pending triangles, unresolved mask counts, first unresolved cone:",
      len(todo),stopped,first)
```
