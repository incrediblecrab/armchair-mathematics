```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import time, hashlib
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
# Exact face completions for the rank-seven charts at lambda1+mu1-nu1=1.
# A floating LP proposes a generic auxiliary hive, never an exclusion.
# Only verified integer heights and explicit integral kernel directions count.
n=7
V=[(i,j) for j in range(8) for i in range(8-j)]
ix={p:i for i,p in enumerate(V)}
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<7: tri((i,j),(i+1,j),(i,j+1))
    if i+j<6: tri((i+1,j),(i,j+1),(i+1,j+1))
R=np.zeros((63,36),dtype=np.int64)
for s,(e,t) in enumerate((e,t) for e,t in sorted(edges.items()) if len(t)==2):
    R[s,list(e)+t]=[1,1,-1,-1]
paths=[[ix[i,0] for i in range(8)],[ix[7-i,i] for i in range(8)],
       [ix[0,i] for i in range(8)]]
D=np.zeros((3,7,36),dtype=np.int64)
for u,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[u,i,[p,q]]=[-1,1]
G=(D[:,:-1]-D[:,1:]).reshape(18,36)
inner=[ix[p] for p in V if min(*p,7-sum(p))>0]
RI=R[:,inner]
anti=[(q,j) for q in range(1,8) for j in range(8-q,8)]
A=np.array([D[2,q+j-8]-D[0,q-1]-D[1,j-1] for q,j in anti])
def mask(v): return sum(1<<int(i) for i in np.flatnonzero(v))
def unpack(m):
    while m:
        u=m&-m; yield u.bit_length()-1; m-=u
# Represent every necessary equality by the rhombus rows it forces to zero.
flat=[]
for a in np.vstack((G,A)):
    x=linprog(np.ones(63),A_eq=R.T,b_eq=a,bounds=(0,1),method="highs").x
    S=np.flatnonzero(x>.5)
    assert np.array_equal(R[S].sum(axis=0),a)
    flat.append(sum(1<<int(i) for i in S))
def aw8(i,j):
    k=i+j-8
    return np.array([int(k<=p) for p in range(1,8)]+[-int(i<=p) for p in range(1,8)]+
                    [-int(j<=p) for p in range(1,8)])
aw={(i,j):aw8(i,j) for i in range(1,9) for j in range(1,9) if i+j>8}
dom={ij:tuple({(mask(a-b<0),mask(a-b>0)) for b in aw.values() if np.any(a>b)})
     for ij,a in aw.items()}
allowed=[[0]*64 for _ in range(3)]
for u in range(3):
    for m in range(64):
        for j in range(6):
            if not m>>j&1: allowed[u][m]|=flat[6*u+j]
def chart(l,m,n,q):
    lm=l>>1
    if q>=2: lm &= ~(1<<(q-2))
    if q<=6: lm |= 1<<(q-1)
    w=allowed[0][lm]|allowed[1][m>>1]|allowed[2][n>>1]
    supp=n|(l<<7)|(m<<14)
    for j in range(8-q,8):
        if not any((neg&supp)==0 and (pos&supp)!=0 for neg,pos in dom[q+1,j+1]):
            w |= flat[18+anti.index((q,j))]
    return w
def cost(m):
    return sum((m&((1<<j)-(1<<i)))==0 for i,j in combinations(range(8),2))
valid=[m for m in range(128) if cost(m)<=9]
costs=list(map(cost,range(128)))
shape=Counter(); boundary={}
early=Counter()
for l in valid:
    for m in valid:
        if l>m or costs[l]+costs[m]>13: continue
        for n in valid:
            if costs[l]+costs[m]+costs[n]>13: continue
            if not ((l|m)&1): early["both leading gaps zero"]+=1; continue
            options=[(a,b) for a,b in ((l,m),(m,l)) if b&1]
            if any(a.bit_count()>=4 for a,b in options):
                early["four distinct nonempty charts"]+=1; continue
            ch=tuple(tuple(chart(a,b,n,1+i) for i in unpack(a)) for a,b in options)
            shape[ch]+=1
            boundary.setdefault(ch,(l,m,n))
print("Unbounded top-Weyl supports, initial screen:",dict(early),
      "remaining",sum(shape.values()),"different chart systems",len(shape),flush=True)

# The chart is feasible by the lifted rank-eight Horn inequalities. Its
# actual tight facets are a subset of the potential flats above. For any
# auxiliary integral hive vanishing there, subtract a sufficiently small
# positive multiple of its boundary, use rational Horn feasibility, and
# add back the auxiliary hive. This realizes its positive rhombus slacks
# simultaneously in the actual chart. Directions below are then two-sided.
X=((np.arange(1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
Z=X@RI.T
invisible=[int.from_bytes(np.packbits(Z[:,i]==0,bitorder="little").tobytes(),"little")
           for i in range(63)]
allvec=((1<<(1<<15))-1)^1
@lru_cache(None)
def binary_dim(zero):
    b=allvec
    for i in unpack(zero):
        b &= invisible[i]
        if not b: return 0
    return min(2,b.bit_count())

# Include nonbinary directions too. A modular pivot proves a rank LOWER
# bound only; here we need an UPPER bound, so explicitly construct and
# check the nullspace over the integers using fraction-free elimination.
@lru_cache(None)
def kernel(zero):
    rows=[list(map(int,RI[i])) for i in unpack(zero)]
    piv=[]; t=0
    for j in range(15):
        u=next((k for k in range(t,len(rows)) if rows[k][j]),None)
        if u is None: continue
        rows[u],rows[t]=rows[t],rows[u]
        a=rows[t][j]
        from math import gcd
        for k,r in enumerate(rows):
            if k==t or not r[j]: continue
            b=r[j]; v=[a*x-b*y for x,y in zip(r,rows[t])]
            g=gcd(*v)
            rows[k]=[x//g for x in v] if g else v
        piv.append(j); t+=1
    ds=[]
    for f in sorted(set(range(15))-set(piv))[:2]:
        d=[Fraction(int(i==f)) for i in range(15)]
        for k,j in enumerate(piv): d[j]=Fraction(-rows[k][f],rows[k][j])
        den=lcm(*(x.denominator for x in d))
        d=tuple(int(x*den) for x in d)
        assert all(sum(a*b for a,b in zip(RI[i],d))==0 for i in unpack(zero))
        ds.append(d)
    return tuple(ds)
pool=[]
x,y=np.array(V).T
for p in range(8):
    for v in (x,y,x+y): pool.append(np.minimum(0,v-p))
for a,b in V:
    for sig in (-1,1):
        pool.append(np.minimum(np.minimum(0,sig*(x-a)),sig*(b-y)))
pool=list({tuple(map(int,h)):h for h in pool}.values())
allrows=(1<<63)-1
seeds=[]
for h in pool:
    z=R@h
    assert np.all(z>=0)
    if np.any(z): seeds.append((mask(z>0),h))
@lru_cache(None)
def basic(W):
    a=0
    for u,h in seeds:
        if not (u&W): a |= u
    return binary_dim(allrows^a)
def value(ch,fn):
    return min(4,max(sum(1+fn(w) for w in group) for group in ch))
hard={ch:v for ch,v in shape.items() if value(ch,basic)<4}
print("Before cone completion; unresolved:",sum(hard.values()),
      "different forced-row sets:",len({w for ch in hard for g in ch for w in g}),flush=True)

# Discover the relative-interior support of the forced-flat cone. The
# capped sum objective allows all attainable positive rows simultaneously
# by homogeneity. We rely only on the support actually verified.
obj=np.r_[np.zeros(36),-np.ones(63)]
ub=np.column_stack((-R,np.eye(63)))
bd=[(0,0) if i in (ix[0,0],ix[7,0],ix[0,7]) else (None,None) for i in range(36)]+[(0,1)]*63
families=Counter(w for ch in hard for g in ch for w in g)
aux={}; cache={}; rejects=Counter(); proofs=hashlib.sha256()
def fast(W):
    if W in cache: return cache[W]
    u=0
    for s,h in seeds:
        if not W&s: u|=s
    for s in aux:
        if not W&s: u|=s
    return len(kernel(allrows^u))
def complete(W):
    if W in cache: return cache[W]
    k=fast(W)
    if k==2 or len(kernel(W))==k:
        cache[W]=k; return k
    ids=list(unpack(W))
    q=linprog(obj,A_ub=ub,b_ub=np.zeros(63),
              A_eq=np.column_stack((R[ids],np.zeros((len(ids),63)))) if ids else None,
              b_eq=np.zeros(len(ids)) if ids else None,bounds=bd,method="highs")
    if q.x is not None:
        v=[Fraction(float(x)).limit_denominator(10000) for x in q.x[:36]]
        den=lcm(*(x.denominator for x in v))
        if den<1000000:
            h=np.array([int(x*den) for x in v],dtype=np.int64)
            z=R@h
            if np.all(z>=0) and np.all(z[ids]==0):
                s=mask(z>0)
                if s not in aux:
                    aux[s]=h; proofs.update(repr((s,h.tolist())).encode())
                k=max(k,len(kernel(allrows^s)))
            else: rejects["uncertified proposal"]+=1
        else: rejects["large denominator"]+=1
    else: rejects["no proposal"]+=1
    cache[W]=k
    return k

out=Counter(); sub=Counter(); examples=[]; pending=0
# Try densely constrained charts first so their small certificates can be
# reused as seeds on less constrained faces.
for ch,v in sorted(hard.items(),key=lambda z:-max(w.bit_count() for g in z[0] for w in g)):
    if time.monotonic()-start>260: pending+=v; continue
    val=value(ch,complete)
    out[val]+=v
    l,m,n=boundary[ch]
    if val<4:
        sub[(val,costs[l]+costs[m]+costs[n])]+=v
        if len(examples)<4: examples.append((l,m,n,val,[[complete(w) for w in g] for g in ch]))
print("Certified threshold on formerly unresolved supports:",dict(sorted(out.items())),
      "not processed",pending)
print("Top-Weyl supports with a positive first input gap certified >=4:",
      early["four distinct nonempty charts"]+sum(shape.values())-sum(hard.values())+out[4])
print("Examples still below threshold (l,m,n,lower bound,chart dimension lower bounds):",examples)
print("Verified additional integer hive supports:",len(aux),"rejected proposals:",dict(rejects),
      "certificate replay SHA256:",proofs.hexdigest(),"seconds",round(time.monotonic()-start,1))
```
