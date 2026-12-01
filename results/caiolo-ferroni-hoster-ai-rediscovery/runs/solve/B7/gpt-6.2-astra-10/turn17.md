```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import time
start=time.monotonic()
V=range(1,32)
ALL=(1<<32)-2
lines=[[(u,u^v) for u in V if u<(u^v)] for v in range(32)]

def fingerprint(S):
    c=[(S>>v)&1 for v in range(32)]
    # Canonical invariant, NOT assumed complete: all matches tested for
    # actual linear equivalence below.
    for _ in range(2):
        tags=[(c[v],tuple(sorted((min(c[a],c[b]),max(c[a],c[b])) for a,b in lines[v]))) for v in V]
        tt=sorted(set(tags))
        num={val:i+1 for i,val in enumerate(tt)}
        c=[0]+[num[t] for t in tags]
        if len(tt)==31:break
    return tuple(sorted(tags)),c

def iso(A,B,a,b):
    if A==B:return True
    D=defaultdict(list)
    for v in V:D[b[v]].append(v)
    # Choose any basis; try all possible images with identical color
    # and identical membership on the growing span.
    span=[0]; steps=[]
    while len(span)<32:
        v=min((v for v in V if v not in span),key=lambda v:len(D[a[v]]))
        ext=[v^s for s in span]; steps.append((v,ext));span+=ext
    def rec(k,img):
        if k==5:return True
        v,ext=steps[k]
        for t in D[a[v]]:
            if t in img:continue
            nxt=[s^t for s in img]
            if all(a[u]==b[w] and ((A>>u)^(B>>w))&1==0 for u,w in zip(ext,nxt)):
                if rec(k+1,img+nxt):return True
        return False
    return rec(0,[0])

# Precompute the 374 binary subspaces and all their proper subspaces.
levels=[[0]]
for r in range(5):
    nxt=set()
    for Z in levels[-1]:
        el=[i for i in V if Z>>i&1]+[0]
        for v in V:
            if not (Z>>v&1):nxt.add(Z|sum(1<<(u^v) for u in el))
    levels.append(sorted(nxt))
subs=sum(levels,[]);rk=[j for j,L in enumerate(levels) for _ in L]
lower=[[j for j in range(i) if subs[j]&~Z==0] for i,Z in enumerate(subs)]
hyp=[[j for j in low if rk[j]+1==rk[i]] for i,low in enumerate(lower)]
@lru_cache(None)
def aug(d,parts):
    f=[0]*(d+1)
    for s,F,m in parts:
        for i,c in enumerate(F):
            for j in range(d-s+1):f[i+j]+=(-1)**(d-s+1)*m*c
    return tuple(f)

def check(S):
    # A subspace W is a flat representative iff S intersection W spans W.
    spans=[S&W for W in subs]
    flat=[not any(spans[j]==spans[i] for j in hs) for i,hs in enumerate(hyp)]
    if not flat[-1]:return None
    F=[None]*len(subs);F[0]=(1,)
    for i in range(1,len(subs)):
        if not flat[i]:continue
        dic=Counter((rk[j],F[j]) for j in lower[i] if flat[j])
        parts=tuple(sorted((s,f,m) for (s,f),m in dic.items()))
        F[i]=aug(rk[i],parts)
    h=list(F[-1])
    for s,f,m in parts:
        for j,c in enumerate(f):h[j+5-s]+=(-1)**(5-s)*m*c
    a=h[0];b=h[1]-4*a;c=h[2]-6*a-2*b
    assert h==[a,4*a+b,6*a+2*b+c,4*a+b,a,0]
    return a,b,c

level=[0];tested=0;worst=None;counts=[]
for k in range(16):
    counts.append(len(level))
    for S in level:
        for T in (S,ALL^S):
            g=check(T)
            if g is None:continue
            a,b,c=g;disc=b*b-4*a*c;tested+=1
            if disc<0:print("HIT binary rank 5", [i for i in V if T>>i&1],g,disc);raise SystemExit
            if worst is None or disc*worst[1]<worst[0]*b*b:worst=(disc,b*b,T,g)
    if k==15:break
    seen=set();buckets=defaultdict(list);new=[]
    for S in level:
        for v in V:
            T=S|(1<<v)
            if T==S or T in seen:continue
            seen.add(T);sig,c=fingerprint(T)
            if any(iso(T,B,c,b) for B,b in buckets[sig]):continue
            buckets[sig].append((T,c));new.append(T)
    level=new
    if k in [6,10,13]:print("finished level",k,"elapsed",round(time.monotonic()-start,1),flush=True)
print("All binary rank-five simple matroids (hence all binary rank-five matroids):",tested)
print("Orbit counts of point subsets of size 0..15:",counts)
print("Worst normalized discriminant:",worst,"elapsed",round(time.monotonic()-start,1))
```
