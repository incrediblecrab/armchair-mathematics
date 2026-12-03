```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Test the seven remaining small-slot profiles. For one quota at a time,
# require the ENTIRE restricted sumset of each cap cell, not merely its
# pair-orientation cube. All cells must fit simultaneously at the same center.
profiles = [
    (3,0,1,1,3,3,3,1,3), (3,1,1,1,1,3,3,2,3),
    (4,0,3,0,3,1,3,4,0), (4,1,1,1,1,1,3,3,3),
    (5,0,3,1,1,3,1,3,1), (5,1,1,1,1,2,3,1,3),
    (6,1,1,1,1,3,1,3,1)
]
Y=np.array([(i%3,i//3) for i in range(9)])
templates={}
for pp in profiles:
    ts=set()
    for j in product(*(range(n+1) for n in pp)):
        if sum(j)!=9 or np.any(j@Y%3): continue
        opt=tuple(sorted(((n,min(i,n-i)) for n,i in zip(pp,j) if 0<i<n),
                         key=lambda k:(-(k[0]-k[1]),-k[0],k[1])))
        if sum(s for _,s in opt)>=4: ts.add(opt)
    templates[pp]=ts
allopts=set.union(*templates.values())
print("distinct quota templates:",len(allopts),flush=True)

p=3**np.arange(5)
v=np.arange(243)[:,None]//p%3
V=np.column_stack((v,-v.sum(axis=1)%3))
A=((v[:,None]+v[None,:])%3)@p
N=(-v%3)@p
third=N[A]
D=np.flatnonzero(np.arange(243)<N)
holes=(V==1).sum(axis=1)!=(V==2).sum(axis=1)
assert holes.sum()==102
P=np.array(list(permutations(range(6))))
act=(V[:,P][:,:,:5]@p).T
ad=np.minimum(act,N[act])
front=[((),holes)]
cubes={}
for t in range(1,6):
    seen=set(); nxt=[]; centered=[]
    for ds,h in front:
        for x in D:
            ds1=tuple(sorted(ds+(int(x),)))
            if ds1 in seen: continue
            c=h[A[x]] & h[A[N[x]]]
            if not np.any(c): continue
            im=np.sort(ad[:,ds1],axis=1)
            seen.update(map(tuple,im.tolist()))
            nxt.append((ds1,c))
            if t>=4:
                stab=act[np.all(im==ds1,axis=1)]
                cs=set(map(int,np.flatnonzero(c)))
                while cs:
                    z=min(cs); centered.append((ds1,z))
                    imz=stab[:,z]
                    cs.difference_update(map(int,imz)); cs.difference_update(map(int,N[imz]))
    front=nxt; cubes[t]=centered
assert [len(cubes[t]) for t in (4,5)]==[191,143]

# Bitsets would need ternary translations anyway; use direct 243-point
# group permutations. A cell of quota n-s is reflected, reducing to s.
def erode(h,ds):
    for d in ds: h=h[A[d]] & h[A[N[d]]]
    return h

def cap(points):
    ss=set(points)
    return len(ss)==len(points) and all(int(third[x,y]) not in ss
                                       for x,y in combinations(points,2))

@lru_cache(maxsize=16384)
def sums(points,s):
    if s==0: return (0,)
    return tuple(sorted({int((v[list(q)].sum(axis=0)%3)@p)
                         for q in combinations(points,s)}))

def local(ds,n,ok):
    # The first midpoint is zero by cell translation. Each other midpoint
    # delta must permit taking both endpoints at one midpoint and neither
    # at the other, in both orders, with all remaining slots freely oriented.
    s=len(ds); mids=[0]
    pools=[]
    for i in range(1,s):
        h=erode(ok,ds[1:i]+ds[i+1:])
        pools.append(tuple(map(int,np.flatnonzero(h & h[N]))))
    seen_sums=set()
    def fill(points,mid):
        # All s-sums have to fit. On adding x the only new sums are
        # x plus an (s-1)-sum of earlier points.
        off=int(N[mid])
        pts=tuple(sorted(points))
        idx=A[off,list(sums(pts,s))]
        if not ok[idx].all(): return
        need=n-len(pts)
        if need==0:
            res=tuple(sorted(map(int,idx)))
            if res not in seen_sums:
                seen_sums.add(res); yield res
            return
        def extend(pts,start,left):
            aa=A[off,list(sums(pts,s-1))]
            valid=np.all(ok[A[:,aa]],axis=1)
            valid[:start]=False
            valid[list(pts)]=False
            valid[[int(third[x,y]) for x,y in combinations(pts,2)]]=False
            xs=np.flatnonzero(valid)
            if len(xs)<left: return
            for x in xs[:len(xs)-left+1]:
                q=tuple(sorted(pts+(int(x),)))
                if left==1:
                    res=tuple(sorted(map(int,A[off,list(sums(q,s))])))
                    if res not in seen_sums:
                        seen_sums.add(res); yield res
                else:
                    yield from extend(q,int(x)+1,left-1)
        yield from extend(pts,0,need)
    def place(i,pts,m):
        if i==s:
            yield from fill(pts,m); return
        for delta in pools[i-1]:
            q=pts+(int(A[delta,ds[i]]),int(A[delta,N[ds[i]]]))
            if cap(q):
                yield from place(i+1,q,int(A[m,delta]))
    yield from place(1,(ds[0],int(N[ds[0]])),0)

@lru_cache(None)
def assignments(ds,opt):
    if not opt: return ((),)
    n,s=opt[0]
    out=set()
    for pick in combinations(range(len(ds)),s):
        g=tuple(ds[i] for i in pick)
        rest=tuple(x for i,x in enumerate(ds) if i not in pick)
        for tail in assignments(rest,opt[1:]):
            if tail and opt[1]==opt[0] and g>tail[0][1]: continue
            out.add(((n,g),)+tail)
    return tuple(sorted(out))

def solve(h,groups):
    if not groups: return bool(h[0])
    n,ds=groups[0]
    tail=groups[1:]
    others=tuple(d for _,g in tail for d in g)
    ok=erode(h,others)
    for res in local(ds,n,ok):
        if not tail: return True
        hh=np.all(h[A[:,res]],axis=1)
        if solve(hh,tail): return True
    return False

viable=set()
for t in (5,4):
    pending={opt for opt in allopts if sum(s for n,s in opt)==t}
    for ds,c in cubes[t]:
        if not pending: break
        h=holes[A[c]]
        for opt in tuple(pending):
            for groups in assignments(ds,opt):
                if solve(h,groups):
                    viable.add(opt); pending.remove(opt); break
    print("slots",t,"impossible full-cell Minkowski templates:",sorted(pending),flush=True)
for pp in profiles:
    bad=templates[pp]-viable
    print(pp,"excluded by "+str(min(bad,key=lambda t:(len(t),t))) if bad else "open")
```
