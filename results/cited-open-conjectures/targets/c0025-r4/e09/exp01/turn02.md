```python
import os, shutil, tempfile
from pathlib import Path
from collections import Counter
from fractions import Fraction
import numpy as np

print("Local group software:", {k:bool(shutil.which(k)) for k in ("sage","gap","g++")})
for p in ("/usr/share/gap/pkg","/usr/local/share/gap/pkg","/opt/homebrew/share/gap/pkg"):
    if Path(p).is_dir():
        print("Local GAP data:",p,[x.name for x in Path(p).iterdir()
              if x.name.lower().startswith(("primgrp","ctbllib","tomlib","atlasrep"))])

# Triality-fixed Chevalley generators in the split natural D4 module.
M = np.zeros((8,8),np.uint8)
for a in range(8):
    for b in range(8):
        v,x,y = 0,a,b
        while y:
            if y&1: v ^= x
            x <<= 1
            if x&8: x ^= 0b1011
            y >>= 1
        M[a,b] = v
I = np.eye(8,dtype=np.uint8)
def mm(a,b):
    return np.bitwise_xor.reduce(M[a[..., :, :,None],b[...,None,:,:]],axis=-2)
def root(i,t,negative=False):
    a=I.copy()
    pairs = [[(0,1),(5,4)],[(1,2),(6,5)],[(2,3),(7,6)],[(2,7),(3,6)]][i]
    for j,k in pairs:
        if negative: j,k=k,j
        a[j,k]=t
    return a
def short(t,negative=False):
    t2=M[t,t]
    return mm(mm(root(0,t,negative),root(2,t2,negative)),root(3,M[t2,t2],negative))
def weyl(t):
    ti=int(np.flatnonzero(M[t]==1)[0])
    return mm(mm(short(t),short(ti,True)),short(t))
tor=mm(weyl(2),weyl(1))
gens=[short(t) for t in (1,2,4)]+[short(t,True) for t in (1,2,4)]+[root(1,1),root(1,1,True),tor]
N=2**12*(2**8+2**4+1)*(2**6-1)*(2**2-1)
def rref(a):
    a=a.copy()
    for i in range(len(a)):
        piv=[(int(np.flatnonzero(r)[0]),k) for k,r in enumerate(a[i:],i)]
        j,k=min(piv)
        a[[i,k]]=a[[k,i]]
        a[i]=M[np.flatnonzero(M[a[i,j]]==1)[0],a[i]]
        for k in range(len(a)):
            if k!=i: a[k]^=M[a[k,j],a[i]]
    return a
def orbit(dim):
    v=I[:dim].copy()
    pts=[v]
    ix={v.tobytes():0}
    perms=[]
    for p in pts:
        row=[]
        for g in gens:
            k=rref(mm(p,g.T))
            key=k.tobytes()
            if key not in ix:
                ix[key]=len(pts)
                pts.append(k)
            row.append(ix[key])
        perms.append(row)
    s=np.array(perms,dtype=np.uint16).T.copy()
    assert all(len(np.unique(g))==len(pts) for g in s)
    print("orbit dimension, degree:",dim,len(pts),flush=True)
    return s
line,plane=orbit(1),orbit(2)
assert (line.shape[1],plane.shape[1])==(2457,819)
work=Path(tempfile.mkdtemp(prefix="triality-",dir="."))
np.savez_compressed(work/"actions.npz",line=line,plane=plane,gens=gens)
print("Triality action artifact:",str(work/"actions.npz"),flush=True)

# Enumerate a point stabilizer by its faithful orbit on a test tuple.
# The known upper bound |G|/n and the final distinct-tuple count certify
# that no stabilizer element was missed and that the tuple separates H.
def tree(s,nH):
    rng=np.random.default_rng(42)
    a=rng.choice(s.shape[1],size=8,replace=False).astype(np.uint16)[None,:]
    seen={a[0].tobytes()}
    levels=[]
    while len(seen)<nH:
        blocks=[];parents=[];labels=[]
        for j,g in enumerate(s):
            b=g[a]
            take=[]
            for i,key in enumerate(b.view('V16').ravel().tobytes()[0:0]):
                pass
            for i,row in enumerate(b):
                key=row.tobytes()
                if key not in seen:
                    seen.add(key)
                    take.append(i)
            if take:
                parents.extend(take)
                labels.extend([j]*len(take))
                blocks.append(b[take])
        assert blocks and len(seen)<=nH,("tuple orbit",len(seen),nH)
        levels.append((np.array(parents,dtype=np.int32),np.array(labels,dtype=np.uint8)))
        a=np.concatenate(blocks)
    return levels

for tag,s,hgen in [('819',plane,[0,1,2,3,4,5,6]),('2457',line,[0,1,2,6,7,8])]:
    n=s.shape[1]; nH=N//n
    s=s[hgen]
    assert np.all(s[:,0]==0)
    levels=tree(s,nH)
    lens=[1]+[len(p) for p,j in levels]
    assert sum(lens)==nH
    counts=[np.zeros(m,dtype=np.uint16) for m in lens]
    for k in range(0,n,96):
        v=np.arange(k,min(k+96,n),dtype=np.uint16)[None,:]
        a=v
        counts[0]+=v.shape[1]
        for i,(par,j) in enumerate(levels,1):
            a=s[j[:,None],a[par]]
            counts[i]+=np.count_nonzero(a==v,axis=1).astype(np.uint16)
    hist=Counter(dict(zip(*[u.tolist() for u in np.unique(np.concatenate(counts),return_counts=True)])))
    assert 0 not in hist and sum(hist.values())==nH and hist[n]==1
    mass=n*sum(Fraction(c,f) for f,c in hist.items())
    assert mass.denominator==1
    D=N-int(mass)
    print("3D4(2) degree",tag,"H",nH,"histogram",sorted(hist.items()),
          "|G|",N,"D",D,"delta",Fraction(D,N),"margin",325*D-89*N,flush=True)
```
