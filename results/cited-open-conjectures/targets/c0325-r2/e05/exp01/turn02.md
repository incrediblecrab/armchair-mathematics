```python
from pathlib import Path
import pickle, sys
from itertools import combinations
from collections import Counter
import numpy as np

work = Path("/tmp/f4_shared_C_m03w__2e")
sys.path.insert(0,str(work))
import seedlib as L
seeds,totals,F,G = pickle.loads((work/"catalogue.pkl").read_bytes())
N = L.N
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
U = [(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)]
Cmask = [L.mask(i for i,n in enumerate(N[:4]) if dot(n[:2],u)>0) for u in U]

# The orbit of a regular point meets every F4 chamber. Check the count
# as well, using the exponents 1,5,7,11 of F4.
seen={(2,4,8,16)}
todo=list(seen)
while todo:
    v=todo.pop()
    for n in N:
        d=2*dot(v,n)
        assert d%dot(n,n)==0
        w=tuple(x-(d//dot(n,n))*y for x,y in zip(v,n))
        if w not in seen:
            seen.add(w)
            todo.append(w)
ambient=set()
for v in seen:
    a=[dot(v,n) for n in N]
    assert all(a)
    ambient.add(L.mask(i for i,t in enumerate(a) if t>0))
assert len(ambient)==len(seen)==1152

line = {tuple(sorted((i,j))):f for f in F[2] for i,j in combinations(L.inds(f),2)}
def is_layer(block,prev):
    return all(line[i,j]&prev for i,j in combinations(L.inds(block),2))
def polysizes(ds):
    p=1
    for d in ds: p*=sum(1<<(13*j) for j in range(d+1))
    return p
def upand(X,n):
    allbits=(1<<n)-1
    out=np.full(1<<n,allbits,dtype=np.uint16)
    out[X]=X
    for j in range(n):
        tmp=out.reshape(-1,2,1<<j)
        tmp[:,0] &= tmp[:,1]
    return out

details=[]
stats=Counter()
for s,parts,orb,hard in seeds:
    towers=[]
    for A,B in parts:
        for a,b in [(A,B),(B,A)]:
            if len({L.prim(N[i][2:]) for i in L.inds(a)}) != 1: continue
            assert is_layer(a,15) and is_layer(b,15|a)
            towers.append((a,b))
    assert towers
    a,b=towers[0]
    ids=list(L.inds(s))
    sizes=tuple(sorted([a.bit_count(),b.bit_count()]))
    X=np.array(sorted({(m&15) | (L.mask(j for j,i in enumerate(ids) if m>>i&1)<<4)
                       for m in ambient}),dtype=np.uint16)
    assert len(X)==8*(sizes[0]+1)*(sizes[1]+1)
    fibers=[tuple(map(int,X[X%16==c]>>4)) for c in Cmask]
    assert all(len(f)==len(X)//8 for f in fibers)
    # Within each C sector, a gives distinct ordered affine thresholds:
    # their pairwise crossings project to C by the checked line condition.
    # At any fixed level between those thresholds, the b thresholds too
    # are distinct by is_layer(b,15|a). Every point of the sector thus
    # realizes (|a|+1)(|b|+1) masks, proving all projections are full.
    baseinfo=[]
    pc=np.array([i.bit_count() for i in range(4096)],dtype=np.uint8)
    for k,c in enumerate(Cmask):
        binfo=[]
        if k<4:
            for priv in fibers[k]:
                base=c|(priv<<4)
                Y=X^base
                ok=np.zeros(4096,dtype=bool); ok[Y]=True
                qu=np.unique(np.bitwise_or.outer(Y,Y))
                J=upand(Y,12)[qu]
                assert np.all((J&qu)==qu)
                lat=bool(ok[J].all())
                cj=upand(np.array(Cmask,dtype=np.uint16)^c,4)[qu%16]
                sync=lat and bool(np.all((J%16)==cj))
                profile=tuple(sum(1<<(13*(t^priv).bit_count()) for t in f) for f in fibers)
                full=sum(z<<(13*(c^d).bit_count()) for z,d in zip(profile,Cmask))
                match=full==polysizes((1,3)+sizes)
                unif=all(z==polysizes(sizes) for z in profile)
                stats[sizes,match,lat,sync,unif]+=1
                binfo.append((priv,profile,match,lat,sync,unif))
        baseinfo.append(binfo)
    details.append((s,sizes,towers,fibers,baseinfo))
(work/"chambers.pkl").write_bytes(pickle.dumps((Cmask,details)))
print("sector masks",Cmask,"ambient regions",len(ambient))
print("bases on orbit representatives, up to antipodes; [sizes, polynomial, lattice, projection preserves all joins, uniform private polynomial]:")
for key,n in sorted(stats.items()): print(key,n)
print("minimum synchronized uniform bases per seed per antipodal sector:",
      min(sum(z[-1] and z[-2] for z in rows) for *_,info in details for rows in info[:4]))
print("histogram profile counts per sector:",
      Counter(len({row[1] for row in rows}) for *_,info in details for rows in info[:4]))
```
