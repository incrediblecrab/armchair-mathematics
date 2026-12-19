```python
import itertools as it
import numpy as np
from collections import Counter
from math import gcd
from functools import reduce

# Project the (0,0,7) unit facet without bounding the partition sizes.
# At delta_1=1 there is one 1 below row 1. If mu_1>mu_2, putting it
# in row p+1 gives exactly the rank-seven fiber
# (lambda[1:]+e_{p-1},mu[1:],nu[1:]), for each p=1,...,7 with
# lambda[p-1]>lambda[p]. Here p is the zero-based original row.
# Indeed the special 1 is leftmost; the ballot constraint for 1,2
# is automatic since the original first row contains mu_1-1 ones.
#
# Prepending the first index to a rank-seven Horn triple preserves
# its Schubert coefficient. Thus every such fiber is nonempty:
# its slack is original slack - 1 + [p is in the lifted I].
# Only a *lower Weyl* tie of the original target can cause equality.
# First do the entire subdomain with no such tie; then record cases
# certified even without this assumption by mere class occupancy.

# Exact rational dimension witnesses for rank 7, stored by boundary
# gap support. Two distinct nonparallel differences of LR tableaux,
# even from different seeds, give dim>=2: add both seeds. On any
# Horn-strict target with these gaps allowed the sum embeds after
# sufficiently large scaling (Horn + saturation). By Fulton and
# the proved c=2 stretching theorem, dim>=2 implies c>=3.
n=7
masklim=1<<18
v1=np.zeros(masklim,np.int32); v2=np.zeros_like(v1)
ids={}; objects={}; nfib=nwords=0
def pmask(x):
    return sum((1<<r) for r in range(len(x)-1) if x[r]>x[r+1])
def column(b):return tuple(int(i<b) for i in range(n))
partitions=sorted({tuple(x+y for x,y in zip(column(a),column(b)))
                   for a in range(7) for b in range(a+1)})
def keep(key,d,obj):
    z=reduce(gcd,(abs(x) for x in d),0)
    if not z:return
    if next(x for x in d if x)<0:z=-z
    d=tuple(x//z for x in d)
    if d not in ids:ids[d]=len(ids)+1
    j=ids[d]
    if not v1[key]:
        v1[key]=j
        objects[key,j]=obj
    elif v1[key]!=j and not v2[key]:
        v2[key]=j
        objects[key,j]=obj

# Companion tableaux: column entries in row l of the straight shape
# specify which skew rows contain letter l. Check the original skew
# column constraints explicitly; companion column strictness is ballot.
subs=[list(it.combinations(range(7),h)) for h in range(7)]
for a in range(7):
    for b in range(a+1):
        m=tuple(x+y for x,y in zip(column(a),column(b)))
        mm=pmask(m)<<6
        words=[]
        for C in subs[a]:
            for D in subs[b]:
                if any(c>d for c,d in zip(C,D)):continue
                N=[[0]*7 for _ in range(7)]
                for col in (C,D):
                    for l,r in enumerate(col):N[r][l]+=1
                u=tuple(map(sum,N))
                need=tuple(max(sum(N[r+1][:l+1])-sum(N[r][:l]) for l in range(7))
                           for r in range(6))
                ar=tuple(x for row in N for x in row)
                words.append((need,u,ar))
        for x in partitions:
            gx=tuple(x[r]-x[r+1] for r in range(6)); mx=pmask(x)
            first={}
            for need,u,ar in words:
                if any(s>g for s,g in zip(need,gx)):continue
                nwords+=1
                if u not in first:
                    first[u]=ar;nfib+=1;continue
                y=tuple(z+t for z,t in zip(x,u))
                key=mx|mm|(pmask(y)<<12)
                if v2[key]:continue
                old=first[u]
                keep(key,tuple(t-z for t,z in zip(ar,old)),(x,m,y,old,ar))
# Propagate two distinct directions, not two copies of the same direction.
for k in range(18):
    h=1<<k
    a=v1.reshape(-1,2*h);b=v2.reshape(-1,2*h)
    for t in (a[:,:h],b[:,:h]):
        a0=a[:,h:];b0=b[:,h:]
        np.copyto(b0,t,where=(b0==0)&(a0!=0)&(a0!=t)&(t!=0))
        np.copyto(a0,t,where=(a0==0)&(t!=0))
print("rank-seven seed generation:",nfib,"fibers",nwords,"tableaux;",
      len(ids),"primitive directions;",np.count_nonzero(v2),"supports of dimension >=2",flush=True)

def cost(s):
    k=v=0
    for i in range(7):
        k=0 if s>>i&1 else k+1; v+=k
    return v
masks=[s for s in range(128) if cost(s)<=9]
# All gaps omitted by the support are zero. At an eligible p the
# *smallest* compressed support occurs when the gap just above p was
# one. Larger values only add a support bit. The gap below p opens.
def compressed(l,p):
    z=l>>1
    if p>1:z &= ~(1<<(p-2))
    if p<7:z |= 1<<(p-1)
    return z
def bound(l,m,v):
    # If mu_1=mu_2 we do not apply the unrestricted deletion formula.
    if not m&1:return None
    d=[]
    for p in range(1,8):
        if not (l>>(p-1)&1):continue
        k=compressed(l,p)|((m>>1)<<6)|((v>>1)<<12)
        d.append(3 if v2[k] else 2 if v1[k] else 1)
    return tuple(d)
stats=Counter(); unresolved=Counter(); example={}
for l,m,v in it.product(masks,repeat=3):
    if cost(l)+cost(m)+cost(v)>13:continue
    # delta_2=2-g_lambda,1-g_mu,1+g_nu,1 >=2
    if (l|m)&1 and not v&1:continue
    B=[b for b in (bound(l,m,v),bound(m,l,v)) if b is not None]
    if not B:
        stats["both leading input gaps zero"]+=1;continue
    occ=max(map(len,B)); lo=max(map(sum,B))
    if occ>=4:stats["closed even with arbitrary Weyl ties"]+=1
    elif lo>=4:stats["additionally closed without lower Weyl ties"]+=1
    else:
        stats["not certified without lower ties"]+=1
        unresolved[tuple(sorted(max(B,key=sum)))]+=1
        example.setdefault(tuple(sorted(max(B,key=sum))),(l,m,v))
print("top-unit common-boundary projection, ordered supports:",dict(stats))
print("unresolved class bounds in positive-top-gap no-lower-tie case:",
      sorted(unresolved.items()),example)
```


