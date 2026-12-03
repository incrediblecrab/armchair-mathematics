```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

def oracle(q,s):
    m,L=q-1,5*q
    n=5 if s==1 else 7
    V=(np.eye(5,dtype=int) if s==1 else
       np.vstack((np.eye(4,dtype=int),np.ones(4,int),np.zeros(4,int),[1,1,0,0])))
    pts=(np.vstack((V,1-V,[1,1,0,0,0],[0,0,1,1,0])) if s==1 else
         np.vstack((np.column_stack((V,np.zeros(n,int))),np.column_stack((1-V,np.ones(n,int))))))
    def lifts(x):
        r=x%q
        return (r,r-q) if r else (0,)
    def profiles():
        if s==1:
            for y in range(5*m+1):
                for z in range(q):
                    t=(-3*y-z)%q
                    for d in product(*(lifts(-y-b) for b in (z,z,t,t,0))):
                        if sum(d)==L-2*y-z-t:
                            yield d,y,(z,t)
        else:
            for a,b in product(range(-m,m+1),repeat=2):
                for f in product(lifts(-a-b),lifts(-a-b),lifts(-a),lifts(-a)):
                    for y in range(0,L+1,q):
                        c=L-2*y-sum(f)-a-b
                        if -m<=c<=m:
                            yield f+(a,c,b),y,()
    rows=[]
    for d,y,e in profiles():
        p=tuple(max(x,0) for x in d)
        b=tuple(max(-x,0) for x in d)
        r=y-sum(b)
        if 0<=r<=sum(m-abs(x) for x in d):
            rows.append((p,b,r,e))
    rows.sort(key=lambda t:max(t[0]+t[1]+t[3]))
    if rows:
        P,B,R,E=(np.array(x,np.int32) for x in zip(*rows))
    @lru_cache(maxsize=40000)
    def w(cap):
        if not rows or sum(cap)<L: return None
        A,U,ext=np.split(np.array(cap,np.int32),[n,2*n])
        start=0
        for end in (12,80,480,len(rows)):
            end=min(end,len(rows))
            if end<=start: continue
            sl=slice(start,end)
            room=np.minimum(A-P[sl],U-B[sl])
            ok=((room.min(axis=1)>=0)&(room.sum(axis=1)>=R[sl])
                &(E[sl]<=ext).all(axis=1))
            ids=np.flatnonzero(ok)
            if ids.size:
                k=int(ids[0]); i=start+k; rr=room[k].tolist(); g=[0]*n
                for _ in range(int(R[i])):
                    j=max(range(n),key=lambda j:rr[j]-g[j])
                    g[j]+=1
                u=tuple(map(int,np.r_[P[i]+g,B[i]+g,E[i]]))
                assert sum(u)==L and all(x<=a for x,a in zip(u,cap)) and not any(np.array(u)@pts%q)
                return u
            start=end
        return None
    return w

def canonical(c,s):
    n=5 if s==1 else 7
    pairs=list(zip(c[:n],c[n:2*n]))
    def pack(p,ex):
        return tuple(x for x,y in p)+tuple(y for x,y in p)+tuple(ex)
    def sort4(p):
        return sorted(p[:2])+sorted(p[2:4])+p[4:]
    p=sort4(pairs)
    if s==1:
        return min(pack(p,c[-2:]),pack(p[2:4]+p[:2]+p[4:],c[-2:][::-1]))
    return min(pack(p,()),pack(sort4([(y,x) for x,y in pairs]),()))

def generation(q,s,parents,deadline):
    D=12 if s==1 else 14
    # The band is closed under flooring all capacities by 2:
    # sum(c)+D > 10q => sum(floor(c/2))+D > 5q.
    threshold=10*q-D+1; m=q-1
    w=oracle(q,s)
    seen=set(); maximal=set()
    roots=[tuple(2*x+1 for x in p) for p in parents]
    stack=sorted(roots,key=sum)
    while stack:
        c=stack.pop()
        if sum(c)<threshold: continue
        c=canonical(c,s)
        if c in seen: continue
        seen.add(c)
        if len(seen)%1024==0 and monotonic()>deadline:
            return None,len(seen),len(roots)
        # Coordinate cuts from a witness partition its avoidance condition.
        # Box overlaps are harmless: previously visited upper corners are cached.
        v=None
        if sum(c)-threshold>=q//2 and q>=4:
            mid=tuple(min(x,3*q//4) for x in c)
            if mid!=c: v=w(mid)
        if v is None: v=w(c)
        if v is None:
            if all(w(c[:i]+(x+1,)+c[i+1:]) is not None
                   for i,x in enumerate(c) if x<m):
                maximal.add(c)
        else:
            slack=sum(c)-threshold
            for i,x in enumerate(v):
                if x and c[i]-x+1<=slack:
                    stack.append(c[:i]+(x-1,)+c[i+1:])
    return sorted(maximal),len(seen),len(roots)

for s,D in ((1,12),(2,14)):
    parents=[(0,)*D]
    deadline=monotonic()+126
    for q in (2,4,8,16,32):
        t=monotonic()
        result,nodes,roots=generation(q,s,parents,deadline)
        if result is None:
            print("partial generation",s,q,"boxes",nodes,flush=True)
            break
        parents=result
        hist=sorted(Counter(10*q-sum(c) for c in result).items())
        print("support",s,"q",q,"maximal-bad orbits by length deficit 10q-|S|",hist,
              "visited",nodes,"roots",roots,"seconds",round(monotonic()-t,2),flush=True)
        if q>=8 and result:
            print("longest bad box",max(result,key=sum),flush=True)
        if not parents or monotonic()>deadline: break
```

