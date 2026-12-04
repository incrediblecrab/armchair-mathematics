```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="slack9_"))
src = r'''
from math import comb
from functools import lru_cache
import hashlib, random
import numpy as np

def L(a,r):
    return sum(comb(a,j) for j in range(r+1))

def products(p,q):
    return tuple(2*L(p+2*i,i)*L(q+8-2*i,4-i) for i in range(5))

masks=np.arange(512)
pr=np.array([[(int(w)&((1<<k)-1)).bit_count() for w in masks] for k in range(10)],dtype=np.int16)
D=np.maximum.reduce([pr[k,:,None]+pr[k,None,:]-k for k in range(10)])
T=[(u,w,c) for u in range(5) for c in range(5-u) for w in range(512)
   if D[w,w]>=max(2*u,2*c+2*w.bit_count()-9)]
U,W,C=np.array(T,dtype=np.int16).T
S=pr[9,W]
G=D[W[:,None],W[None,:]] < np.maximum(U[:,None]+U[None,:],(C+S)[:,None]+(C+S)[None,:]-9)
anc=sorted(np.flatnonzero(U+C==4),key=lambda j:int(W[j]))
assert [T[j] for j in anc]==[(k//2,(1<<k)-1,4-k//2) for k in range(10)]
assert not np.diag(G).any()
for k,i in enumerate(anc):
    for l,j in enumerate(anc):
        a,b=k//2,l//2
        assert (not G[i,j])==(a+b<=min(k,l)<=max(k,l)<=a+b+1)
        if k<l:
            assert (not G[i,j])==(l==k+1)

def scope(p,q,k):
    active=(U<=p)&(C<=q)&(U+C<4)
    if k>=0:
        if U[anc[k]]>p or C[anc[k]]>q: return None
        active &= ~G[anc[k]]
    return np.flatnonzero(active)

def weights(p,q):
    return [comb(p,u)*comb(q,c) for u,w,c in T]

def rows(g):
    return [int.from_bytes(b,'little') for b in np.packbits(g,axis=1,bitorder='little')]

def indices(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def merged(ids):
    g=G[np.ix_(ids,ids)]
    classes={}
    for i,b in enumerate(rows(g)):
        classes.setdefault(b,[]).append(i)
    groups=list(classes.values())
    reps=[v[0] for v in groups]
    return [[int(ids[j]) for j in v] for v in groups],g[np.ix_(reps,reps)]

def peel(g,w,mode):
    deg=g.sum(axis=1).tolist()
    rng=random.Random(mode)
    jitter=[rng.randrange(100000) for _ in w]
    if mode==0: key=lambda i:(deg[i],i)
    elif mode==1: key=lambda i:(-w[i],deg[i],i)
    elif mode==2: key=lambda i:(deg[i]/w[i],i)
    elif mode==3: key=lambda i:(-deg[i],-w[i],i)
    else: key=lambda i:(deg[i]*(50000+jitter[i])//100000,i)
    order=sorted(range(len(w)),key=key)
    adj=rows(g[np.ix_(order,order)])
    rem=[w[i] for i in order]
    live=(1<<len(w))-1
    terms=[]
    while live:
        cand=live
        chosen=[]
        while cand:
            v=(cand&-cand).bit_length()-1
            chosen.append(v)
            cand &= adj[v]
        t=min(rem[i] for i in chosen)
        for i in chosen:
            rem[i]-=t
            if rem[i]==0: live ^= 1<<i
        terms.append((t,tuple(order[i] for i in chosen)))
    return terms

def checkcover(g,w,terms):
    total=[0]*len(w)
    for a,h in terms:
        assert a>0
        for j,i in enumerate(h):
            assert all(g[i,k] for k in h[:j])
            total[i]+=a
    assert all(x>=y for x,y in zip(total,w))
    return sum(a for a,h in terms)

def checkpairs(p,q):
    wt=weights(p,q)
    for k in range(9):
        j,h=anc[k:k+2]
        if not wt[j]*wt[h]: continue
        neighborhood=sum(w for w,x,y in zip(wt,G[j],G[h]) if not(x or y))
        u=k//2
        c=4-u
        if k%2==0:
            assert neighborhood<=products(p,q)[u]
        else:
            A=p+2*u+1; B=q+2*c-1
            N=L(A,u)*L(B,c)+L(A,u+1)*L(B,c-1)
            P,Q=products(p,q)[u:u+2]
            assert neighborhood<=N
            assert (N-P)*(u+1)==comb(A-1,u)*((p-1)*L(B,c-1)-(u+1)*comb(B,c))
            assert (N-Q)*c==comb(B-1,c-1)*((q-1)*L(A,u)-c*comb(A,u+1))
            assert c*comb(B,c)>=q*L(B,c-1)
            assert (u+1)*comb(A,u+1)>=p*L(A,u)
            assert N<=max(P,Q)
'''
(work/"s9.py").write_text(src)
sys.path.insert(0,str(work))
from s9 import *
print("module:",work,flush=True)
print("types:",len(T),"nonanchor counts (u,c,count):",
      [(u,c,sum((U==u)&(C==c)).item()) for u in range(4) for c in range(4-u)])
for p in range(1,13):
    for q in range(p,20): checkpairs(p,q)
d=[comb(q+8,4)-512*L(2*q,3) for q in range(16384,16389)]
diff=[]
while d:
    diff.append(d[0])
    d=[b-a for a,b in zip(d,d[1:])]
print("tail forward differences:",diff)
assert min(diff)>0
for p,q in [(2,2),(2,3)]:
    w=weights(p,q)
    print("p,q,products",p,q,products(p,q),flush=True)
    for k in range(-1,10):
        ids=scope(p,q,k)
        if ids is None: continue
        groups,g=merged(ids)
        ww=[sum(w[j] for j in h) for h in groups]
        a=0 if k<0 else w[anc[k]]
        results=[]
        for mode in range(8):
            cv=peel(g,ww,mode)
            results.append((a+checkcover(g,ww,cv),mode,len(cv)))
        print("anchor,length -1=none:",k,"forced weight",a,"raw/merged/isolated",len(ids),len(ww),sum(~g.any(axis=1)),
              "total",a+sum(ww),"best (upper,mode,terms)",min(results),flush=True)
```
