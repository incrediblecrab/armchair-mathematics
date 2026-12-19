```python
from itertools import permutations
from functools import lru_cache
from math import comb
import numpy as np
import time

p = 1009

@lru_cache(None)
def comp(n,d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(n-1,d-i))

def shift(r,t):
    return tuple(max(0,(a-h+1)//2) for h,a in zip(r,t))

@lru_cache(None)
def art(n,d):
    return tuple(a for a in comp(n,d) if all(x<=j for j,x in enumerate(a)))

@lru_cache(None)
def signs(n):
    return {a:(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
            for a in permutations(range(n))}

@lru_cache(None)
def coeff(n,C,c):
    if min(c)<0 or max(c)>=n: return ()
    D=comb(n,2)
    sg=signs(n)
    return tuple((i,v) for i,a in enumerate(art(n,D-C))
                 if (v:=sg.get(tuple(x+y for x,y in zip(c,a)),0)))

def echelon(M,kernel=False):
    M=np.array(M,dtype=np.int32,copy=True)%p
    h,w=M.shape
    i=0; piv=[]
    for j in range(w):
        a=np.flatnonzero(M[i:,j])
        if not len(a): continue
        v=i+a[0]
        if v!=i: M[[v,i]]=M[[i,v]]
        M[i,j:]=M[i,j:]*pow(int(M[i,j]),-1,p)%p
        z=i+1+np.flatnonzero(M[i+1:,j])
        if len(z):
            M[z,j:]=(M[z,j:]-M[z,j,None]*M[i,j:])%p
        piv.append(j); i+=1
        if i==h: break
    if not kernel: return i
    free=sorted(set(range(w))-set(piv))
    H=np.zeros((w,len(free)),dtype=np.int32)
    H[free,np.arange(len(free))]=1
    for v,j in reversed(list(enumerate(piv))):
        H[j]=-(M[v,j+1:].astype(np.int64)@H[j+1:])%p
    return i,H

def space(n,B,r):
    ts=comp(n,3); data={}; w=0
    for t in ts:
        h=(0,)*n if r is None else shift(r,t)
        C=B-sum(h)
        d=len(art(n,comb(n,2)-C)) if 0<=C<=comb(n,2) else 0
        data[t]=(w,h,C,d)
        w+=d
    return data,w

def test_matrix(n,B,r):
    data,w=space(n,B,r); rows=[]
    for k in range(1,B+1):
        for s in range(1,(3 if r is None else min(3,2*k))+1):
            for t in comp(n,3-s):
                h=(0,)*n if r is None else shift(r,t)
                for c in art(n,B-k-sum(h)):
                    b=tuple(x+y for x,y in zip(h,c))
                    row=np.zeros(w,dtype=np.int32)
                    for j in range(n):
                        tt=t[:j]+(t[j]+s,)+t[j+1:]
                        v,hh,C,d=data[tt]
                        if d:
                            cc=tuple(x+k*(l==j)-hh[l] for l,x in enumerate(b))
                            for i,a in coeff(n,C,cc): row[v+i]=a
                    if row.any(): rows.append(row)
    return np.stack(rows) if rows else np.empty((0,w),dtype=np.int32)

def projected(n,B,r,H):
    unres,_=space(n,B,None)
    data,_=space(n,B,r); rows=[]
    for t,(_,h,C,d) in data.items():
        if not d: continue
        v,_,_,ud=unres[t]
        for c in art(n,C):
            b=tuple(x+y for x,y in zip(c,h))
            row=np.zeros(H.shape[1],dtype=np.int32)
            if ud:
                for i,a in coeff(n,B,b): row+=a*H[v+i]
            rows.append(row%p)
    return echelon(np.stack(rows)) if rows and H.shape[1] else 0

for n,profiles in [(5,[3,1,2,4]),(4,[1,2,3])]:
    st=time.monotonic()
    for B in range(comb(n,2)+4):
        M=test_matrix(n,B,None)
        _,H=echelon(M,True)
        values=[]
        for z in profiles:
            r=(0,)*z+(1,)*(n-z)
            A=test_matrix(n,B,r)
            classical=A.shape[1]-echelon(A)
            image=projected(n,B,r,H)
            assert image<=classical
            values.append((classical,image))
        print("n,B,unrestricted; (capped nullity, projected rank) in zero-count order",
              n,B,H.shape[1],profiles,values,flush=True)
    print("seconds",round(time.monotonic()-st,2),flush=True)
```
