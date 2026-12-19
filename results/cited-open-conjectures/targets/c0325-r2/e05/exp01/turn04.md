```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import reduce, lru_cache
from math import gcd
import numpy as np

seeds = {
 (3,5): [4080,592368,395120,6320240,397104,411440,460592,419376,2500144,593744,460624,462608,444176,935696,1459984,2508560,3588368,1455632,1480208,2528784],
 (4,4): [133104,69488,198512,2158704,200496,2507568,2254384,4351536,200528,722768,724752,1491728,2540304,3290640,6436368,9606672,9744912,13677072,7401488,986880,10066176,6920448]}
def prim(v):
    d=reduce(gcd,v,0)
    if next(x for x in v if x)<0: d=-d
    return tuple(x//d for x in v)
def mask(I): return sum(1<<int(i) for i in I)
C=[(1,0,0,0),(0,1,0,0),(1,-1,0,0),(1,1,0,0)]
N=C+sorted({prim(v) for v in product((-1,0,1),repeat=4)
            if sum(map(bool,v)) in (1,2,4)}-set(C))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
todo=[(2,4,8,16)]; seen=set(todo); amb=set()
while todo:
    v=todo.pop()
    val=[dot(v,n) for n in N]
    assert all(val)
    amb.add(mask(i for i,t in enumerate(val) if t>0))
    for n,t in zip(N,val):
        m,d=divmod(2*t,dot(n,n)); assert not d
        w=tuple(x-m*y for x,y in zip(v,n))
        if w not in seen: seen.add(w); todo.append(w)
assert len(amb)==1152
CM=[15,11,10,2,0,4,5,13]
# Abstract common separation masks going around the base in either orientation.
cm=[0,1,3,7,15,14,12,8]
dist=[x.bit_count() for x in cm]
pairs=list(combinations_with_replacement(range(8),2))
sectorup=[mask(k for k in range(8) if (cm[i]|cm[j])&~cm[k]==0) for i,j in pairs]
Ds=[D for D in range(256) if D&16]  # sector 4 is the antipode
def minimum(D):
    z=reduce(int.__and__,[cm[i] for i in range(8) if D>>i&1])
    return cm.index(z) if z in cm and D>>cm.index(z)&1 else -1
mn={D:minimum(D) for D in Ds}
sub={D:mask(d for d in Ds if d&~D==0) for D in Ds}
ar=np.arange(256,dtype=np.uint8)
sh=np.array([1<<k for k in range(8)],dtype=np.uint16)
def intern(table,x):
    if x not in table: table[x]=len(table)
    return table[x]
columns={}; signatures={}; profiles={}
def signature(f):
    valid=np.zeros((8,256),dtype=bool)
    for k,z in enumerate(f): valid[k,z]=True
    upper=valid.copy()
    inter=np.where(valid,ar,np.uint8(255))
    for j in range(8):
        v=upper.reshape(8,-1,2,1<<j); v[:,:,0]|=v[:,:,1]
        v=inter.reshape(8,-1,2,1<<j); v[:,:,0]&=v[:,:,1]
    viable=(upper.T@sh).astype(np.uint8)
    assert np.all(viable&16)
    # Row D contains the private intersection of the upper bounds across
    # sectors D. Only use it when all sectors of D actually have an upper.
    interD=np.empty((256,256),dtype=np.uint8)
    interD[16]=inter[4]
    fails=np.zeros((256,256),dtype=bool)
    for D in Ds:
        if D!=16:
            bit=(D^16)&-(D^16)
            np.bitwise_and(interD[D^bit],inter[bit.bit_length()-1],out=interD[D])
        k=mn[D]
        fails[D]=True if k<0 else ~valid[k,interD[D]]
    flags=[int.from_bytes(row.tobytes(),"little")
           for row in np.packbits(fails.T,axis=1,bitorder="little")]
    cols=[]
    for (i,j),su in zip(pairs,sectorup):
        ulist=np.unique(np.bitwise_or.outer(f[i],f[j])).tolist()
        ds={}
        for u in ulist:
            d=int(viable[u])&su
            ds[d]=ds.get(d,0)|flags[u]
        cols.append(intern(columns,tuple(sorted((d,fl&sub[d]) for d,fl in ds.items()))))
    return intern(signatures,tuple(cols))
def poly(sizes):
    out=1
    for d in sizes: out*=sum(1<<(13*j) for j in range(d+1))
    return out
powpc=[1<<(13*t.bit_count()) for t in range(256)]
rows=[]
for sizes,S in seeds.items():
    for s in S:
        ids=[i for i in range(4,24) if s>>i&1]
        fs=[set() for _ in range(8)]
        for m in amb:
            fs[CM.index(m&15)].add(mask(j for j,i in enumerate(ids) if m>>i&1))
        fs=[np.array(sorted(f),dtype=np.uint8) for f in fs]
        assert all(len(f)==(sizes[0]+1)*(sizes[1]+1) for f in fs)
        tab={}
        for k,eps in product(range(4),(1,-1)):
            bases=Counter()
            for h in fs[k]:
                f=[fs[(k+eps*i)%8]^h for i in range(8)]
                p=tuple(sum(powpc[v] for v in bucket) for bucket in f)
                bases[intern(profiles,p),signature(f)]+=1
            tab[k,eps]=bases
        rows.append((s,sizes,tab))
print("profile/signature/column types",len(profiles),len(signatures),len(columns),flush=True)

col=list(columns); sig=list(signatures); prof=list(profiles)
@lru_cache(None)
def colok(a,b):
    return not any((f|g)>>(d&e)&1 for d,f in col[a] for e,g in col[b])
@lru_cache(None)
def lattice(a,b):
    return all(colok(i,j) for i,j in zip(sig[a],sig[b]))
@lru_cache(None)
def match(a,b,target):
    return sum((x*y)<<(13*q) for x,y,q in zip(prof[a],prof[b],dist))==target

results=Counter(); ranges={}; mixed_example=None; firstbad=None
for i,(s,ds,A) in enumerate(rows):
    for t,dt,B in rows[i:]:
        kind=(ds,dt)
        target=poly((1,3)+ds+dt)
        # r=0,...,3 and eps=+/- give every projective symmetry.
        # Reducing the second sector mod 4 uses the antipode of its base.
        for r,eps in product(range(4),(1,-1)):
            total=hit=lat=0
            for k in range(4):
                for (p,a),v in A[k,1].items():
                    for (q,b),w in B[(r+eps*k)%4,eps].items():
                        n=v*w; total+=n
                        if not match(min(p,q),max(p,q),target): continue
                        hit+=n
                        if lattice(min(a,b),max(a,b)): lat+=n
                        elif firstbad is None: firstbad=(s,t,r,eps,k,p,q,a,b)
            results[kind,"instances"]+=1
            results[kind,"base pairs"]+=total
            results[kind,"matches"]+=hit
            results[kind,"matching lattice"]+=lat
            results[kind,"no simultaneous base"]+=int(lat==0)
            a,b=ranges.get(kind,(lat,lat)); ranges[kind]=(min(a,lat),max(b,lat))
            if s==592368 and t==69488 and (r,eps)==(1,-1):
                mixed_example=(s,t,r,eps,total,hit,lat)
for key,n in results.items(): print(key,n)
print("range of simultaneous antipodal base pairs per instance",ranges)
print("mixed control",mixed_example)
print("first polynomial-matching nonlattice combination, if any",firstbad)
```
