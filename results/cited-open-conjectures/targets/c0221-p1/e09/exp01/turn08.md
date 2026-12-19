```python
from functools import lru_cache
from itertools import permutations
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

p = 1009

@lru_cache(None)
def comp(n,d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(n-1,d-i))

@lru_cache(None)
def art(n,d):
    return tuple(a for a in comp(n,d) if all(x<=j for j,x in enumerate(a)))

@lru_cache(None)
def signs(n):
    return {a:(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
            for a in permutations(range(n))}

@lru_cache(None)
def vand(n,C,c):
    if min(c)<0 or max(c)>=n: return ()
    sg=signs(n)
    return tuple((i,z) for i,a in enumerate(art(n,comb(n,2)-C))
                 if (z:=sg.get(tuple(x+y for x,y in zip(c,a)),0)))

def shift(r,t):
    return tuple(max(0,(a-h+1)//2) for h,a in zip(r,t)) if r else (0,)*len(t)

def coordinates(n,B,r):
    data={}; w=0
    for t in comp(n,3):
        h=shift(r,t); C=B-sum(h)
        d=len(art(n,comb(n,2)-C)) if 0<=C<=comb(n,2) else 0
        data[t]=(w,h,C,d)
        w+=d
    return data,w

def mixed(n,B,r,alltargets=False):
    data,w=coordinates(n,B,r)
    J=[]; V=[]; I=[0]
    for k in range(1,B+1):
        for s in range(1,(min(2*k,3) if r else 3)+1):
            for t in comp(n,3-s):
                h=shift(r,t)
                for c in (comp if alltargets else art)(n,B-k-sum(h)):
                    b=tuple(x+y for x,y in zip(c,h)); count=len(J)
                    for j in range(n):
                        tt=t[:j]+(t[j]+s,)+t[j+1:]
                        off,hh,C,d=data[tt]
                        if not d: continue
                        cc=tuple(x+k*(l==j)-hh[l] for l,x in enumerate(b))
                        for i,v in vand(n,C,cc):
                            J.append(off+i); V.append(v)
                    if len(J)>count: I.append(len(J))
    return csr_matrix((V,J,I),shape=(len(I)-1,w),dtype=np.int32)

def eliminate(M,kernel=False):
    M=np.array(M,dtype=np.int32,copy=True)%p
    h,w=M.shape; C=[]; det=1
    for j in range(w):
        i=len(C); z=np.flatnonzero(M[i:,j])
        if not len(z): continue
        v=i+z[0]
        if v!=i: M[[v,i]]=M[[i,v]]
        a=int(M[i,j]); det=det*a%p
        M[i,j:]=M[i,j:]*pow(a,-1,p)%p
        z=i+1+np.flatnonzero(M[i+1:,j])
        if len(z): M[z,j:]=(M[z,j:]-M[z,j,None]*M[i,j:])%p
        C.append(j)
        if i+1==h: break
    if not kernel: return len(C),det
    F=sorted(set(range(w))-set(C))
    H=np.zeros((w,len(F)),dtype=np.int32)
    H[F,np.arange(len(F))]=1
    for i,j in reversed(list(enumerate(C))):
        H[j]=-(M[i,j+1:].astype(np.int64)@H[j+1:])%p
    return H,det

def image(n,B,r,H):
    data,_=coordinates(n,B,None); rows=[]
    for t in comp(n,3):
        h=shift(r,t); off,_,C,d=data[t]
        for c in art(n,B-sum(h)):
            b=tuple(x+y for x,y in zip(c,h))
            row=np.zeros(H.shape[1],dtype=np.int32)
            if d:
                for i,a in vand(n,C,b): row+=a*H[off+i]
            rows.append(row)
    M=np.stack(rows) if rows else np.zeros((0,H.shape[1]),np.int32)
    return eliminate(M)

for n,profiles in [(5,[3,1,2,4]),(4,[1,2,3])]:
    D=comb(n,2); gaps=[]; misses=[]; totals=[0]*len(profiles)
    for B in range(D+4):
        M=mixed(n,B,None)
        H,det=eliminate(M.toarray(),True)
        full=mixed(n,B,None,True)
        todo=np.arange(H.shape[1]); scales={}
        for s in (1,2,3,4,5,6,8,9,10,12,15,18,24,30,36,48,60,72,90,120,180,240,360):
            if not len(todo): break
            Z=(H[:,todo]*s+p//2)%p-p//2
            ok=~(full@Z).any(axis=0)
            if ok.any(): scales[s]=int(ok.sum())
            todo=todo[~ok]
        if len(todo): misses.append((B,len(todo)))
        pairs=[]
        for i,z in enumerate(profiles):
            r=(0,)*z+(1,)*(n-z)
            A=mixed(n,B,r)
            rank,adet=eliminate(A.toarray())
            upper=A.shape[1]-rank
            lower,idet=image(n,B,r,H)
            if lower!=upper: gaps.append((z,B,lower,upper))
            totals[i]+=upper
            pairs.append((upper,lower,adet,idet))
        print("n B / unrestricted nullity, pivot, exact scales / capped (upper,image,pivot,image pivot)",
              n,B,H.shape[1],det,scales,pairs,flush=True)
    print("summary",n,"zero counts",profiles,"totals",totals,
          "projection gaps",gaps,"unreconstructed unrestricted columns",misses,flush=True)
```
