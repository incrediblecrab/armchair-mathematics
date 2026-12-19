```python
import itertools as it
import time
from functools import lru_cache as cache
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

P, M = 101, 127
start = time.monotonic()

@cache(None)
def comp(d,n):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+s for i in range(d+1) for s in comp(d-i,n-1))

@cache(None)
def idx(d,n):
    return {a:i for i,a in enumerate(comp(d,n))}

def add(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def shift(r,c):
    return tuple(int(y>x) for x,y in zip(r,c))

@cache(None)
def classical(n,d):
    bs = comp(d,n)
    v = [h for h in it.product(*(range(i+1) for i in range(n)))
         if sum(h)==n*(n-1)//2-d]
    H = np.zeros((len(bs),len(v)),np.int32)
    for a in it.permutations(range(n)):
        sign=(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
        for l,h in enumerate(v):
            b=sub(a,h)
            if min(b)>=0: H[idx(d,n)[b],l]=sign
    return H

def ker(A):
    A=A.copy()%P
    m,n=A.shape
    piv=[]
    for j in range(n):
        i=len(piv)
        if i==m: break
        nz=np.flatnonzero(A[i:,j])
        if not len(nz): continue
        ii=i+int(nz[0])
        if i!=ii: A[[i,ii]]=A[[ii,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,P)%P
        sel=np.flatnonzero(A[:,j])
        sel=sel[sel!=i]
        A[sel,j:]=(A[sel,j:]-A[sel,j,None]*A[i,j:])%P
        piv.append(j)
    free=np.setdiff1d(np.arange(n),piv).astype(int)
    K=np.zeros((n,len(free)),np.int32)
    K[free,np.arange(len(free))]=1
    K[piv,:]=-A[:len(piv),free]%P
    return K

def stream(rows,w):
    K=None
    while True:
        batch=list(it.islice(rows,96))
        if not batch: return np.eye(w,dtype=np.int32) if K is None else K
        A=np.stack(batch)
        if K is not None: A=A@K%P
        if not np.any(A): continue
        N=ker(A)
        if N.shape[1]==0: return np.empty((w,0),np.int32)
        K=N if K is None else K@N%P

@cache(None)
def modpure(u,d):
    n=len(u)
    bs=comp(d,n)
    if not bs: return np.zeros((0,0),np.int32)
    ix=idx(d,n)
    if u[-1]%P:
        tail=idx(d,n-1)
        L=np.zeros((len(bs),len(tail)),np.int32)
        inv=pow(u[-1]%P,-1,P)
        for i,b in enumerate(bs):
            h=b[-1]; g=b[:-1]
            if h==0: L[i,tail[g]]=1
            else:
                for j in range(n-1):
                    L[i,tail[add(g,j,h)]]=-(u[j]+M*g[j])*inv%P
        lastmin=1
    else:
        L=np.eye(len(bs),dtype=np.int32)
        lastmin=0
    def rows():
        for k in range(1,min(2,d)+1):
            for a in comp(d-k,n):
                if a[-1]>=lastmin:
                    yield sum(((u[j]+M*a[j])%P)*L[ix[add(a,j,k)]] for j in range(n))%P
    K=stream(rows(),L.shape[1])
    return L@K%P

def restrict(r,B,char0):
    n=len(r)
    W=N=0
    bl={}
    for c in comp(2,n):
        s=shift(r,c); d=B-sum(s)
        H=(classical(n,d) if char0 else
           modpure(tuple((1+x+M*y)%P for x,y in zip(r,s)),d))
        bl[c]=(s,H,slice(W,W+H.shape[1]),idx(d,n))
        W+=H.shape[1]; N+=H.shape[0]
    def rows():
        for k in range(1,min(B,n if char0 else 2)+1):
            for t in (1,2):
                for z in comp(2-t,n):
                    sz=shift(r,z)
                    for g in comp(B-k-sum(sz),n):
                        if char0 and any(x>i for i,x in enumerate(g)): continue
                        a=tuple(x+y for x,y in zip(g,sz))
                        row=np.zeros(W,np.int32)
                        for j in range(n):
                            s,H,sl,ix=bl[add(z,j,t)]
                            if H.shape[1]:
                                h=H[ix[sub(add(a,j,k),s)]]
                                row[sl]+=h if char0 else ((1+r[j]+M*a[j])%P)*h
                        if np.any(row): yield row
    if not W: return N,0
    if char0:
        dd={}
        for i,row in enumerate(rows()):
            dd[i]={int(j):ZZ(int(row[j])) for j in np.flatnonzero(row)}
        rank=DomainMatrix.from_dod(dd,(len(dd),W),ZZ).rank()
        return N,W-rank
    return N,stream(rows(),W).shape[1]

def sweep(r):
    n=len(r)
    for B in range(n*(n-1)//2+2,-1,-1):
        N,h=restrict(r,B,True)
        N1,h1=restrict(r,B,False)
        assert N==N1
        print(r,B,N,h,h1,"sec",round(time.monotonic()-start,1),flush=True)
        if h1<h:
            print("JUMP: r,B,N,R,rank_mod =",r,B,N,N-h,N-h1,flush=True)
            return True
    return False

# At q=1 the k=1,2 rows generate all orders in this sweep:
# the bracket multiplier for orders m and (k-1)m is (2-k)m,
# nonzero modulo 101 for 3 <= k <= 12. At q=0 use k <= n.
for r in [(0,0,1,7,23),(0,1,3,11,37),(0,0,0,1,23),(1,1,1,3,37)]:
    if sweep(r): break
    modpure.cache_clear()
```
