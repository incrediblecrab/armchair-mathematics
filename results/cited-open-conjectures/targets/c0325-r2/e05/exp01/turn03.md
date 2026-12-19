```python
from itertools import combinations as comb, product
from collections import Counter
from functools import reduce
from math import gcd
import numpy as np

def prim(v):
    d=reduce(gcd,v,0)
    if next(x for x in v if x)<0: d=-d
    return tuple(x//d for x in v)
def mask(I): return sum(1<<int(i) for i in I)
def inds(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in M[1:]])
               for j,x in enumerate(M[0]) if x)
C=[(1,0,0,0),(0,1,0,0),(1,-1,0,0),(1,1,0,0)]
N=C+sorted({prim(v) for v in product((-1,0,1),repeat=4)
            if sum(map(bool,v)) in (1,2,4)}-set(C))
ind={r:{mask(I) for I in comb(range(24),r)
        if any(det([[N[i][j] for j in J] for i in I]) for J in comb(range(4),r))}
     for r in (2,3,4)}
F={1:{1<<i for i in range(24)},4:{2**24-1}}
for r in (2,3):
    F[r]={mask(j for j in range(24) if (b|1<<j) not in ind[r+1]) for b in ind[r]}
line={(i,j):f for f in F[2] for i,j in comb(inds(f),2)}
def is_layer(b,prev): return all(line[i,j]&prev for i,j in comb(inds(b),2))
def trans(v,a,h):
    x,y=v
    if h: x,y=x+y,x-y
    if a&4: x,y=y,x
    return (x if a&1 else -x,y if a&2 else -y)
G={tuple(N.index(prim(trans(v[:2],a,h)+trans(v[2:],b,h))) for v in N)
   for a,b,h in product(range(8),range(8),range(2))}
fib=[mask(i for i in range(4,24) if prim(N[i][2:])==v) for v in {prim(v[2:]) for v in N[4:]}]
ff=[f for fs in F.values() for f in fs if not f&15 and f.bit_count()>=2]
seen=set(); seeds=[]; counts=Counter()
for I in comb(range(4,24),8):
    s=mask(I)
    if s in seen: continue
    orb={mask(p[i] for i in I) for p in G}
    seen.update(orb)
    chunks=[s&f for f in fib if s&f]
    checks={s&f for f in ff if (s&f).bit_count()>=2}
    towers=[]
    for j in range(1,1<<len(chunks),2):
        a=sum(chunks[k] for k in inds(j)); b=s^a
        if not b or not all((a&q).bit_count()==1 or (b&q).bit_count()==1 for q in checks): continue
        blocks=(1,14,a,b)
        assert all(mask(I) in ind[4] for I in product(*map(inds,blocks)))
        assert all(any((f&k).bit_count()==1 for k in blocks) for fs in F.values() for f in fs if f&(s|15))
        orders=[(u,v) for u,v in ((a,b),(b,a)) if sum(bool(u&f) for f in fib)==1
                and is_layer(u,15) and is_layer(v,15|u)]
        assert orders, (s,blocks)
        towers+=orders
    if towers:
        a,b=towers[0]
        sizes=tuple(sorted((a.bit_count(),b.bit_count())))
        seeds.append((s,sizes))
        counts[sizes]+=len(orb)
assert len(seen)==125970 and len(seeds)==42

dot=lambda a,b:sum(x*y for x,y in zip(a,b))
U=[(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)]
CM=[mask(i for i,n in enumerate(C) if dot(n[:2],u)>0) for u in U]
seen={(2,4,8,16)}; todo=list(seen)
while todo:
    v=todo.pop()
    for n in N:
        d=2*dot(v,n); e=dot(n,n)
        assert d%e==0
        w=tuple(x-d//e*y for x,y in zip(v,n))
        if w not in seen: seen.add(w); todo.append(w)
amb=set()
for v in seen:
    vals=[dot(n,v) for n in N]
    assert all(vals)
    amb.add(mask(i for i,x in enumerate(vals) if x>0))
assert len(amb)==len(seen)==1152
def upand(X,n):
    out=np.full(1<<n,(1<<n)-1,dtype=np.uint16)
    out[X]=X
    for j in range(n):
        tmp=out.reshape(-1,2,1<<j)
        tmp[:,0]&=tmp[:,1]
    return out
def poly(ds):
    p=1
    for d in ds: p*=sum(1<<(13*j) for j in range(d+1))
    return p
stats=Counter(); minima=[]; profiles=Counter()
for s,sizes in seeds:
    ids=list(inds(s))
    X=np.array(sorted({(m&15)|(mask(j for j,i in enumerate(ids) if m>>i&1)<<4) for m in amb}),dtype=np.uint16)
    fibers=[tuple(map(int,X[X%16==c]>>4)) for c in CM]
    assert len(X)==8*(sizes[0]+1)*(sizes[1]+1) and all(len(f)==len(X)//8 for f in fibers)
    for k,c in enumerate(CM[:4]):
        joint=0; pp=set()
        cjoin=upand(np.array(CM,dtype=np.uint16)^c,4)
        for h in fibers[k]:
            Y=X^(c|(h<<4))
            ok=np.zeros(4096,dtype=bool); ok[Y]=True
            qu=np.unique(np.bitwise_or.outer(Y,Y))
            J=upand(Y,12)[qu]
            lat=bool(ok[J].all())
            sync=lat and bool(np.all((J%16)==cjoin[qu%16]))
            prof=tuple(sum(1<<(13*(h^t).bit_count()) for t in f) for f in fibers)
            pp.add(prof)
            match=sum(z<<(13*(c^d).bit_count()) for z,d in zip(prof,CM))==poly((1,3)+sizes)
            unif=all(z==poly(sizes) for z in prof)
            stats[sizes,match,lat,sync,unif]+=1
            joint+=int(sync and unif)
        minima.append(joint); profiles[len(pp)]+=1
print("nice labeled:",dict(counts),"sector masks:",CM)
print("seed reps as 24-bit private masks grouped by sizes:",
      {ds:[s for s,z in seeds if z==ds] for ds in sorted(counts)})
print("sizes, polynomial, lattice, synchronized joins, uniform profile => antipodal base pairs")
for key,n in sorted(stats.items()): print(key,n)
print("synchronized uniform base counts by seed and sector",dict(Counter(minima)))
print("distinct profile counts by seed and sector",dict(profiles))
```
