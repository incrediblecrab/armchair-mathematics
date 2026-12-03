```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
import numpy as np

# Revisit the 26 profiles with at most five quota slots. For a fixed cube
# center and its actual directions, test all additional points of each cell.
# Unlike a color test, this retains the geometry of the common hole set.
Y = np.array([(i % 3, i // 3) for i in range(9)])
def hist(n,k,b):
    if k==1:
        if n<=b: yield (n,)
        return
    for i in range(max(0,n-(k-1)*b),min(n,b)+1):
        for h in hist(n-i,k-1,b): yield (i,)+h
half=np.array(list(hist(9,9,9)),dtype=np.int16)
half=half[np.all(half@Y%3==0,axis=1)]
unit=32**np.arange(9,dtype=np.int64)
aff=np.array([unit[(a*Y[:,0]+b*Y[:,1]+u)%3+3*((c*Y[:,0]+d*Y[:,1]+w)%3)]
              for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3 for u,w in Y])
seen=set(); profiles=[]
for b in range(2,19):
    for tail in hist(18-b,8,b):
        pp=(b,)+tail
        if int(unit@pp) in seen or np.any(pp@Y%3): continue
        orb=set(map(int,aff@pp)); seen.update(orb)
        p=np.array(pp); js=half[np.all(half<=p,axis=1)]
        ss=np.minimum(js,p-js)
        t=int(ss.sum(axis=1).max())
        if t<=5:
            opts={tuple(sorted(((int(n),int(s)) for n,s in zip(p,row) if s),
                               key=lambda q:(-q[0],-q[1])))
                  for row in ss if row.sum()>=3}
            profiles.append((pp,len(orb),t,opts))
assert len(seen)==173611 and len(profiles)==26

p5=3**np.arange(5)
v=np.arange(243)[:,None]//p5%3
V=np.column_stack((v,-v.sum(axis=1)%3))
A=((v[:,None]+v[None,:])%3)@p5
N=(-v%3)@p5
third=N[A]
D=np.flatnonzero(np.arange(243)<N)
holes=(V==1).sum(axis=1)!=(V==2).sum(axis=1)
assert holes.sum()==102
P=np.array(list(permutations(range(6))))
action=(V[:,P][:,:,:5]@p5).T
ad=np.minimum(action,N[action])
front=[((),holes)]
cubes=defaultdict(list)
for t in range(1,6):
    seen=set(); nxt=[]
    for ds,h in front:
        for x in D:
            ds1=tuple(sorted(ds+(int(x),)))
            if ds1 in seen: continue
            c=h[A[x]] & h[A[N[x]]]
            if not c.any(): continue
            im=np.sort(ad[:,ds1],axis=1)
            seen.update(map(tuple,im.tolist()))
            nxt.append((ds1,c))
            if t>=3:
                stabilizer=action[np.all(im==ds1,axis=1)]
                cs=set(map(int,np.flatnonzero(c)))
                while cs:
                    z=min(cs); cubes[t].append((ds1,z))
                    imz=stabilizer[:,z]
                    cs.difference_update(map(int,imz)); cs.difference_update(map(int,N[imz]))
    front=nxt
    print("slots, surviving direction orbits, centered cube orbits:",
          t,len(front),len(cubes[t]),flush=True)

def cap_ok(points):
    ss=set(points)
    return len(ss)==len(points) and all(int(third[x,y]) not in ss
                                       for x,y in combinations(points,2))
def cap_extend(points, pool, r):
    # pool contains allowable points distinct from fixed cap points.
    if r==0: return True
    pool=pool.difference(points)
    pool.difference_update(int(third[x,y]) for x,y in combinations(points,2))
    def rec(chosen,available,k):
        if len(available)<k: return False
        if k<=1: return True
        for a in chosen:
            if len(available)-sum(int(third[a,x]) in available for x in available)//2<k:
                return False
        available=available.copy()
        while len(available)>=k:
            x=available.pop()
            blocked={int(third[x,y]) for y in chosen}
            if rec(chosen+(x,),available-blocked,k-1): return True
        return False
    return rec(points,pool,r)

templates=defaultdict(set)
for _,_,_,opts in profiles:
    for opt in opts: templates[sum(s for _,s in opt)].add(opt)
viable=set()
for t in (3,4,5):
    wanted=set(templates[t])
    for ds,c in cubes[t]:
        if not wanted: break
        full=(1<<t)-1
        H=holes[A[c]]
        @lru_cache(None)
        def body(removed):
            # All positions relative to c that work under every orientation
            # of the slots NOT removed.
            if removed==full: return H
            b=(full^removed)&-(full^removed)
            d=ds[b.bit_length()-1]
            a=body(removed|b)
            return a[A[d]] & a[A[N[d]]]
        @lru_cache(None)
        def single(i,r):
            if not r: return True
            return cap_extend((ds[i],int(N[ds[i]])),
                              set(map(int,np.flatnonzero(body(1<<i)))),r)
        @lru_cache(None)
        def pair(i,j,r):
            # Put slot i at midpoint 0 and slot j at midpoint delta.
            # Taking both endpoints of one slot and neither of the other
            # yields offsets +/-delta. Each unused point x must be legal
            # in both slots, at their respective offsets x and x-delta.
            di,dj=ds[i],ds[j]
            er=body((1<<i)|(1<<j))
            bi,bj=body(1<<i),body(1<<j)
            for delta in np.flatnonzero(er & er[N]):
                fixed=(di,int(N[di]),int(A[delta,dj]),int(A[delta,N[dj]]))
                if not cap_ok(fixed): continue
                pool=set(map(int,np.flatnonzero(bi & bj[A[N[delta]]])))
                if cap_extend(fixed,pool,r): return True
            return False
        @lru_cache(None)
        def compatible(mask,n):
            ix=tuple(i for i in range(t) if mask>>i&1)
            r=n-2*len(ix)
            return all(single(i,r) for i in ix) and all(pair(i,j,r) for i,j in combinations(ix,2))
        @lru_cache(None)
        def assign(mask,opt):
            if not opt: return True
            n,s=opt[0]
            for ii in combinations([i for i in range(t) if mask>>i&1],s):
                g=sum(1<<i for i in ii)
                if compatible(g,n) and assign(mask^g,opt[1:]): return True
            return False
        for opt in list(wanted):
            if assign(full,opt):
                viable.add(opt); wanted.remove(opt)
        body.cache_clear(); single.cache_clear(); pair.cache_clear()
        compatible.cache_clear(); assign.cache_clear()
    print("slots, quota templates tested, templates impossible:",t,len(templates[t]),len(wanted),flush=True)

out=Counter(); weights=Counter(); best=Counter(); survivors=[]
for p,w,t,opts in profiles:
    bad=opts-viable
    label="excluded" if bad else "open"
    out[t,label]+=1; weights[t,label]+=w
    if bad: best[min(bad,key=lambda a:(sum(s for _,s in a),a))]+=1
    else: survivors.append((p,w))
print("profile orbits and labeled profiles:",[(k,out[k],weights[k]) for k in sorted(out)])
print("exclusion templates:",sorted(best.items()))
print("remaining small-slot transverse profiles:",survivors)
```
