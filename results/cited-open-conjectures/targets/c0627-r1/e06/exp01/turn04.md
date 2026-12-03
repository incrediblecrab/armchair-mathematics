```python
import itertools as it
import time
from functools import reduce
from operator import or_
from random import Random
import numpy as np

A = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)])
w = np.array([-1,1,1,1,-2])
I = np.array([[(m>>i)&1 for i in range(5)] for m in range(1,31)])
grid = list(it.product(range(5),repeat=2))
steps = [4**i for i in range(6)]
ALL = (1<<4096)-1
wrap = [sum(1<<x for x in range(4096) if (x//s)%4==0) for s in steps]
G = {p:tuple(i for i,b in enumerate((*A[p[0]],*A[p[1]])) if b) for p in grid}

def shift(x,g):
    if not x or x==ALL: return x
    for i in g:
        z=x&wrap[i]
        x=((x^z)>>steps[i]) | (z<<(3*steps[i]))
    return x

def tables(E):
    a=np.zeros(1,dtype=np.int64)
    cap=np.zeros((5,5),dtype=int)
    for i,j in E:
        cap[i,j]=3
        v=(1<<48)+sum(1<<(8*d) for d in G[i,j])
        a=np.concatenate((a,a+v))
    a=a[(a & sum(1<<(8*d) for d in range(7)))==0]
    code=sum(((-(a>>(8*d+1))&3)<<(2*d)) for d in range(6))
    even=[0]*25
    for z in np.unique((24-(a>>49))*4096+code).tolist():
        even[z//4096]|=1<<(z%4096)
    def margins(c):
        out=[[] for _ in range(25)]
        for h in range(4):
            for v in it.product(*(range(int(d),int(b)+1,4) for d,b in zip(h*w%4,c))):
                out[24-sum(v)//4].append(v)
        return [np.array(x,dtype=int).reshape(-1,5) for x in out]
    full=[0]*25
    cut=I@cap
    for t,(R,C) in enumerate(zip(margins(cap.sum(1)),margins(cap.sum(0)))):
        if not len(R) or not len(C): continue
        r=(-(R@A//4)%4)@np.array([1,4,16])
        c=(-(C@A//4)%4)@np.array([1,4,16])
        supply=R@I.T
        demand=np.minimum(cut[None,:,:],C[:,None,:]).sum(2)
        ok=np.ones((len(R),len(C)),dtype=bool)
        for k in range(30): ok &= supply[:,k,None]<=demand[None,:,k]
        x,y=np.nonzero(ok)
        for z in np.unique(r[x]+64*c[y]).tolist(): full[t]|=1<<z
    assert all(not (x&~y) for x,y in zip(even,full))
    return even,full

def expand(L,p,b):
    v=L
    for _ in range(b):
        v=[x if x==ALL or not y else x|shift(y,G[p]) for x,y in zip(L,v[1:]+[0])]
    return v

def phase(E,L,size,b,block,prior):
    n=len(E)
    D={0:L}
    for lo in reversed(range(0,n,block)):
        pts=E[lo:lo+block]
        k=len(pts)
        H={}
        for m in range(max(0,size-lo),min(size,n-lo)+1):
            upto=min(24,prior+b*(size-m))
            win=[ALL]*(upto+1)
            for s in range(max(0,m-(n-lo-k)),min(m,k)+1):
                old=D[m-s]
                for pat in it.combinations(pts,s):
                    opt=old
                    for p in pat: opt=expand(opt,p,b)
                    win=[x&y for x,y in zip(win,opt)]
                    if not any(win): break
                if not any(win): break
            H[m]=win
        D=H
    return D[size]

# Strengthen the game by revealing, up front, the number of flags in each
# of two groups. Each possible count gets its own strategy; those strategies
# may process the groups in either order. Intersect only after that union.
def splitphase(E,L,size,b,block,prior):
    mid=len(E)//2
    P,Q=E[:mid],E[mid:]
    win=[ALL]*(min(prior,24)+1)
    for s in range(max(0,size-len(Q)),min(size,len(P))+1):
        ways=[]
        for F,n,H,m in [(P,s,Q,size-s),(Q,size-s,P,s)]:
            k=phase(H,L,m,b,block,prior+n*b)
            ways.append(phase(F,k,n,b,block,prior))
        win=[x&(y|z) for x,y,z in zip(win,*ways)]
        if not any(win): break
    return win

def trial(E,L,h,rng):
    a=33-2*h
    orders=[E,rng.sample(E,len(E)),rng.sample(E,len(E)),rng.sample(E,len(E))]
    parts=[((a,1),(h,2)),((h,2),(a,1))]
    Ks=[[0]*(min(24,n*b)+1) for (n,b),_ in parts]
    for level,(order,func,block) in enumerate(
            [(orders[0],phase,1),(orders[1],phase,1),(orders[2],phase,2),
             (orders[3],phase,2),(orders[0],splitphase,1),(orders[1],splitphase,1),
             (orders[2],splitphase,2),(orders[3],splitphase,3)],1):
        for i,((n,b),(m,c)) in enumerate(parts):
            k=func(order,L,m,c,block,n*b)
            Ks[i]=[x|y for x,y in zip(Ks[i],k)]
            K=Ks[i]
            if K[0]&1: return level
            if any(K) and func(order,K,n,b,block,0)[0]&1: return level
    return 0

def orbits():
    perms=[(0,*p,4) for p in it.permutations([1,2,3])]
    maps=[[5*(c[j] if s else r[i])+(r[i] if s else c[j]) for i,j in grid]
          for r in perms for c in perms for s in (0,1)]
    seen=set()
    out=[]
    for h in it.combinations(range(25),7):
        code=sum(1<<z for z in h)
        if code in seen: continue
        orb={sum(1<<f[z] for z in h) for f in maps}
        seen.update(orb)
        out.append((code,len(orb)))
    assert len(seen)==480700
    return out

O=orbits()
print("support orbits",len(O),"weights sum",sum(n for _,n in O),flush=True)
rng=Random(330018)
first=[127,sum(1<<v for v in [0,2,12,23,7,17,13])]
test=first+[x for x,_ in O[:15]]+[x for x,_ in rng.sample(O,50)]
start=time.monotonic()
hist={}
lost=[]
for mask in dict.fromkeys(test):
    E=[p for j,p in enumerate(grid) if not(mask>>j&1)]
    e,f=tables(E)
    for h in range(8,13):
        # Even digits first; spend more effort on full digits if needed.
        a=33-2*h
        ev=phase(E,phase(E,e,a,1,1,2*h),h,2,1,0)[0]&1
        z=-1 if ev else trial(E,f,h,rng)
        hist[h,z]=hist.get((h,z),0)+1
        if not z: lost.append((mask,h))
print("hist by h: -1=even, 1..8=full strategy level, 0=unresolved")
for h in range(8,13):
    print(h,sorted((k,n) for (j,k),n in hist.items() if j==h))
print("unresolved",lost,"seconds",round(time.monotonic()-start,2),flush=True)
```
