```python
from pathlib import Path
import importlib.util
from collections import Counter
from itertools import combinations_with_replacement

src = r'''
import numpy as np
from itertools import combinations, product
from functools import lru_cache
from math import gcd

n = 8
pts = [(i,j) for j in range(n+1) for i in range(n+1-j)]
ix = {p:k for k,p in enumerate(pts)}
bd = [k for k,(i,j) in enumerate(pts) if i*j*(n-i-j)==0]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
edges = []
R = []
for k,(i,j) in enumerate(pts):
    for a,(x,y) in enumerate(dirs[:3]):
        q = (i+x,j+y)
        u = (i+dirs[a-1][0],j+dirs[a-1][1])
        v = (i+dirs[a+1][0],j+dirs[a+1][1])
        if q in ix and u in ix and v in ix:
            row = np.zeros(len(pts),dtype=np.int32)
            row[[k,ix[q]]] = 1
            row[[ix[u],ix[v]]] = -1
            R.append(row)
            edges.append((k,ix[q]))
R = np.array(R)
assert R.shape==(84,45)

def rot(p,s):
    i,j = p
    for _ in range(s): i,j=n-i-j,i
    return i,j

def blocks(m):
    t = [0]+[k for k in range(1,n) if m>>(k-1)&1]+[n]
    return list(zip(t,t[1:]))

cost = [sum((b-a)*(b-a-1)//2 for a,b in blocks(m)) for m in range(128)]
rev = [int(f'{m:07b}'[::-1],2) for m in range(128)]
caps = {}
for m in range(128):
    for side in range(3):
        caps[m,side] = [(ix[rot((i,j),side)],ix[rot((i+1,j),side)])
            for a,b in blocks(m) for j in range(1,b-a)
            for i in range(a,b-j)]

def mat(p):
    # Between equal consecutive boundary slopes, interlacing fixes
    # every parallel slope in the inward triangle to the same value.
    par = list(range(len(pts)))
    def root(k):
        while par[k]!=k:
            par[k]=par[par[k]]
            k=par[k]
        return k
    for k in bd: par[k]=0
    for s,m in enumerate(p):
        for i,j in caps[m,s]: par[root(i)]=root(j)
    z = [root(k) for k in range(len(pts))]
    free=sorted(set(z)-{z[0]})
    B=(np.array(z)[:,None]==np.array(free)[None,:]).astype(np.int32)
    return R@B,B

def orient(p):
    return [p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]

def normals(A):
    rows=set()
    for r in A:
        t=tuple(map(int,r))
        a=next((x for x in t if x),0)
        if a: rows.add(t if a>0 else tuple(-x for x in t))
    return tuple(sorted(rows))

@lru_cache(None)
def triple_indices(m):
    return np.array(list(combinations(range(m),3)), dtype=np.int32)

def rays4(N):
    A=np.array(N,dtype=np.int32)
    X=A[triple_indices(len(A))]
    def det(i,j,k):
        a,b,c=X[:,0],X[:,1],X[:,2]
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])
               -a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])
               +a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    V=np.stack([det(1,2,3),-det(0,2,3),det(0,1,3),-det(0,1,2)],axis=1)
    g=np.gcd.reduce(abs(V),axis=1)
    V=V[g>0]//g[g>0,None]
    sign=np.sign(V[np.arange(len(V)),np.argmax(V!=0,axis=1)])
    return np.unique(V*sign[:,None],axis=0)

def irank(rows):
    piv={}
    for v in rows:
        a=list(map(int,v))
        for i in sorted(piv):
            if a[i]:
                b=piv[i]
                a=[b[i]*x-a[i]*y for x,y in zip(a,b)]
                g=0
                for x in a: g=gcd(x,g)
                if g>1: a=[x//g for x in a]
        i=next((j for j,x in enumerate(a) if x),None)
        if i is not None: piv[i]=a
        if len(piv)==len(a): break
    return len(piv)

@lru_cache(None)
def thin_test(N):
    d=len(N[0])
    A=np.array(N,dtype=np.int32)
    if d==2:
        V=np.array(list(product(range(-3,4),repeat=2)),dtype=np.int32)
        good=V[np.max(abs(V@A.T),axis=1)<=1]
        return irank(good)
    V=rays4(N)
    bad=V[np.max(abs(V@A.T),axis=1)>1]
    return d-irank(bad)
'''
path = Path("ktt8_four_hive_geometry_v1.py")
if not path.exists():
    with path.open("x") as f: f.write(src)
assert path.read_text()==src
spec=importlib.util.spec_from_file_location("kg",path)
kg=importlib.util.module_from_spec(spec)
spec.loader.exec_module(kg)

stats=Counter()
sample={}
for p in combinations_with_replacement(range(128),3):
    d=21-sum(kg.cost[m] for m in p)
    if d not in (2,4) or p>tuple(sorted(kg.rev[m] for m in p)): continue
    stats[d,"patterns"]+=1
    best=-1
    dims=[]
    for q in kg.orient(p):
        A,B=kg.mat(q)
        dims.append(A.shape[1])
        if A.shape[1]==d:
            best=max(best,kg.thin_test(kg.normals(A)))
        if best>=(3 if d==4 else 2): break
    if best<0:
        stats[d,"cap dimension mismatch"]+=1
    elif best>=(3 if d==4 else 2):
        stats[d,"certified if full cap dimension"]+=1
    else:
        stats[d,"remaining",best]+=1
        sample.setdefault((d,best),(p,dims))
print("Rank 8. Masks record positive gaps, bit 0 first in cyclic boundary order.")
print("Initial strata selected by 21 - sum of binomial(block length,2); not assuming this is the fiber dimension.")
for k,v in sorted(stats.items()): print(k,v)
print("First surviving patterns and cap dimensions:",sample)
print("Distinct normal systems tested:",kg.thin_test.cache_info().currsize)
```

