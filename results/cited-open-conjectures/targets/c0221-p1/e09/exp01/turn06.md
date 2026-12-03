```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

p = 1009

@lru_cache(None)
def comp(n,d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(n-1,d-i))

def inc(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

@lru_cache(None)
def index(n,d):
    return {c:i for i,c in enumerate(comp(n,d))}

def piv(M):
    M=M.copy()%p
    h,w=M.shape
    ids=np.arange(h); R=[]; C=[]
    for j in range(w):
        i=len(R)
        nz=np.flatnonzero(M[i:,j])
        if not len(nz): continue
        v=i+nz[0]
        if i!=v:
            ids[[i,v]]=ids[[v,i]]
            M[[i,v]]=M[[v,i]]
        M[i,j:]=M[i,j:]*pow(int(M[i,j]),-1,p)%p
        z=i+1+np.flatnonzero(M[i+1:,j])
        if len(z): M[z,j:]=(M[z,j:]-M[z,j,None]*M[i,j:])%p
        R.append(ids[i]); C.append(j)
        if i+1==h: break
    return R,C,M[:len(R)]

def null(M):
    _,C,T=piv(M)
    w=M.shape[1]; F=sorted(set(range(w))-set(C))
    H=np.zeros((w,len(F)),dtype=np.int64)
    H[F,np.arange(len(F))]=1
    for i,j in reversed(list(enumerate(C))):
        H[j]=-(T[i,j+1:]@H[j+1:])%p
    return H

def inverse(M):
    w=len(M)
    A=np.hstack((M.copy(),np.eye(w,dtype=np.int64)))
    for i in range(w):
        v=i+np.flatnonzero(A[i:,i])[0]
        if v!=i: A[[i,v]]=A[[v,i]]
        A[i]=A[i]*pow(int(A[i,i]),-1,p)%p
        z=np.flatnonzero(A[:,i]); z=z[z!=i]
        A[z]=(A[z]-A[z,i,None]*A[i])%p
    return A[:,w:]

@lru_cache(None)
def tail(u,d):
    ix=index(3,d); keys=[(k,c) for k in range(1,d+1) for c in comp(3,d-k)]
    M=np.zeros((len(keys),len(ix)),dtype=np.int64)
    for i,(k,c) in enumerate(keys):
        for j in range(3): M[i,ix[inc(c,j,k)]]=1+u[j]+2*c[j]
    R,C,_=piv(M)
    F=sorted(set(range(len(ix)))-set(C))
    V=-inverse(M[np.ix_(R,C)])%p
    H=np.zeros((len(ix),len(F)),dtype=np.int64)
    H[F,np.arange(len(F))]=1
    H[C]=V@M[np.ix_(R,F)]%p
    assert not (M@H%p).any()
    return [keys[i] for i in R],C,V,H

def restrict(K,A):
    if not K.shape[1] or not A.size: return K
    out=A@K%p
    out=out[out.any(axis=1)]
    if not len(out): return K
    return K@null(out)%p

@lru_cache(maxsize=256)
def pure(u,d):
    n=len(u); a=n-3; ix=index(n,d)
    groups=[]; w=0
    for l in range(d+1):
        keys,C,V,H=tail(u[a:],l)
        for t in comp(a,d-l):
            groups.append((t,l,keys,C,V,H,w))
            w+=H.shape[1]
    G=np.zeros((len(ix),w),dtype=np.int64)
    for t,l,keys,C,V,H,off in groups:
        dest=np.array([ix[t+c] for c in comp(3,l)],dtype=int)
        G[dest,off:off+H.shape[1]]=H
        if not C: continue
        rhs=np.zeros((len(C),w),dtype=np.int64)
        for j in range(a):
            src=[ix[inc(t,j,k)+c] for k,c in keys]
            rhs+=(1+u[j]+2*t[j])*G[src]
        G[dest[C]]+=V@rhs%p
    K=np.eye(w,dtype=np.int64)
    for k in range(1,d+1):
        if not K.shape[1]: break
        cs=comp(n,d-k)
        Q=np.zeros((len(cs),w),dtype=np.int64)
        for j in range(n):
            src=[ix[inc(c,j,k)] for c in cs]
            weights=np.array([1+u[j]+2*c[j] for c in cs])
            Q+=weights[:,None]*G[src]
        K=restrict(K,Q%p)
    return G@K%p

def shift(r,t):
    return tuple(max(0,(a-h+1)//2) for h,a in zip(r,t))

def sampled(r,B):
    n=len(r); systems={}; w=0; raw=0
    for t in comp(n,3):
        h=shift(r,t); d=B-sum(h)
        if d<0: continue
        raw+=len(comp(n,d))
        order=tuple(sorted(range(n),key=lambda j:r[j]+2*h[j]))
        u=tuple(r[j]+2*h[j] for j in order)
        H=pure(u,d)
        if H.shape[1]:
            systems[t]=(h,order,index(n,d),H,w)
            w+=H.shape[1]
    K=np.eye(w,dtype=np.int64)
    for k in range(1,B+1):
        for s in range(1,min(3,2*k)+1):
            for t in comp(n,3-s):
                if not K.shape[1]: return raw,0
                h=shift(r,t); d=B-k-sum(h)
                bs=[tuple(i+j for i,j in zip(c,h)) for c in comp(n,d)]
                if not bs: continue
                Q=np.zeros((len(bs),K.shape[1]),dtype=np.int64)
                for j in range(n):
                    sys=systems.get(inc(t,j,s))
                    if sys is None: continue
                    sh,order,ix,H,off=sys
                    src=[ix[tuple(b[i]+k*(i==j)-sh[i] for i in order)] for b in bs]
                    weights=np.array([1+r[j]+2*b[j] for b in bs])
                    Q+=weights[:,None]*(H[src]@K[off:off+H.shape[1]]%p)
                Q%=p
                Q=Q[Q.any(axis=1)]
                if len(Q): K=K@null(Q)%p
    return raw,K.shape[1]

for n,z in [(5,3),(5,1),(5,2),(5,4),(4,1),(4,2),(4,3)]:
    st=monotonic(); r=(0,)*z+(1,)*(n-z)
    data=[sampled(r,B) for B in range(comb(n,2)+4)]
    print("q=1 mod 1009",r,"columns",[a for a,b in data],
          "nullities",[b for a,b in data],"seconds",round(monotonic()-st,2),flush=True)
```
