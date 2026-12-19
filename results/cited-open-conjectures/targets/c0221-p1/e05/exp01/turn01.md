```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="two_marks_", dir=".")).resolve()
src = r'''
import itertools as it
import numpy as np
from functools import lru_cache
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

P = 101
M = 127

@lru_cache(None)
def comp(d,n):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+s for i in range(d+1) for s in comp(d-i,n-1))

def inc(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

def shift(r,c):
    return tuple(int(y>x) for x,y in zip(r,c))

def subtract(a,b):
    return tuple(x-y for x,y in zip(a,b))

@lru_cache(None)
def positions(d,n):
    return {a:i for i,a in enumerate(comp(d,n))}

@lru_cache(None)
def classical_pure(n,d):
    bs = comp(d,n)
    derivs = [x for x in it.product(*(range(i+1) for i in range(n)))
              if sum(x)==n*(n-1)//2-d]
    H = np.zeros((len(bs),len(derivs)),np.int32)
    idx = positions(d,n)
    for v in it.permutations(range(n)):
        sign = (-1)**sum(v[i]>v[j] for i in range(n) for j in range(i+1,n))
        for l,h in enumerate(derivs):
            b = subtract(v,h)
            if min(b)>=0: H[idx[b],l]=sign
    return H

def kernel(A, p=P):
    A = np.asarray(A,dtype=np.int32).copy()%p
    m,n = A.shape
    piv = []
    for j in range(n):
        i=len(piv)
        if i==m: break
        nz=np.flatnonzero(A[i:,j])
        if not len(nz): continue
        ii=i+int(nz[0])
        if i!=ii: A[[i,ii]]=A[[ii,i]]
        A[i,j:] = A[i,j:]*pow(int(A[i,j]),-1,p)%p
        sel=np.flatnonzero(A[:,j])
        sel=sel[sel!=i]
        A[sel,j:] = (A[sel,j:]-A[sel,j,None]*A[i,j:])%p
        piv.append(j)
    free=np.setdiff1d(np.arange(n),piv).astype(int)
    K=np.zeros((n,len(free)),np.int32)
    K[free,np.arange(len(free))]=1
    K[piv,:]=-A[:len(piv),free]%p
    return K

def streamed_kernel(rows,w):
    K=None
    while True:
        batch=list(it.islice(rows,128))
        if not batch: return np.eye(w,dtype=np.int32) if K is None else K
        A=np.stack(batch)
        if K is not None: A=A@K%P
        if not np.any(A): continue
        N=kernel(A)
        if N.shape[1]==0: return np.empty((w,0),np.int32)
        K=N if K is None else K@N%P

@lru_cache(None)
def mod_pure(u,d):
    n=len(u)
    bs=comp(d,n)
    if not bs: return np.zeros((0,0),np.int32)
    ix=positions(d,n)
    # Eliminate every coefficient with positive last index using the row
    # k=b_last, a_last=0. The remaining rows are imposed without truncation.
    if u[-1]%P:
        idx=positions(d,n-1)
        L=np.zeros((len(bs),len(idx)),np.int32)
        inv=pow(u[-1]%P,-1,P)
        for i,b in enumerate(bs):
            h=b[-1]; g=b[:-1]
            if h==0: L[i,idx[g]]=1
            else:
                for j in range(n-1):
                    L[i,idx[inc(g,j,h)]]=-(u[j]+M*g[j])*inv%P
        start=1
    else:
        L=np.eye(len(bs),dtype=np.int32)
        start=0
    def rows():
        for k in range(1,d+1):
            for a in comp(d-k,n):
                if a[-1]<start: continue
                yield sum(((u[j]+M*a[j])%P)*L[ix[inc(a,j,k)]] for j in range(n))%P
    K=streamed_kernel(rows(),L.shape[1])
    return L@K%P

def restrict(r,B,classical):
    n=len(r)
    W=0
    blocks={}
    count=0
    for c in comp(2,n):
        s=shift(r,c); d=B-sum(s)
        H=(classical_pure(n,d) if classical else
           mod_pure(tuple((1+x+M*y)%P for x,y in zip(r,s)),d))
        blocks[c]=(s,H,slice(W,W+H.shape[1]),positions(d,n))
        count+=H.shape[0]
        W+=H.shape[1]
    def rows():
        for k in range(1,B+1):
            for t in (1,2):
                for z in comp(2-t,n):
                    sz=shift(r,z)
                    for g in comp(B-k-sum(sz),n):
                        # Classically the mixed output is pure harmonic,
                        # and its shifted Artin coordinates determine it.
                        if classical and any(y>i for i,y in enumerate(g)): continue
                        a=tuple(x+y for x,y in zip(g,sz))
                        row=np.zeros(W,np.int32)
                        for j in range(n):
                            c=inc(z,j,t)
                            s,H,sl,idx=blocks[c]
                            if H.shape[1]:
                                b=subtract(inc(a,j,k),s)
                                row[sl]+=(1 if classical else (1+r[j]+M*a[j])%P)*H[idx[b]]
                        if np.any(row): yield row
    if not W: return count,0
    if classical:
        dd={}
        for i,row in enumerate(rows()):
            dd[i]={int(j):ZZ(int(row[j])) for j in np.flatnonzero(row)}
        rk=DomainMatrix.from_dod(dd,(len(dd),W),ZZ).rank()
        return count,W-rk
    return count,streamed_kernel(rows(),W).shape[1]

def sweep(r, degrees):
    for B in degrees:
        N,h=restrict(r,B,True)
        N1,h1=restrict(r,B,False)
        assert N==N1
        print("r",r,"B",B,"cols",N,"classical_nullity",h,"q1_mod101_nullity",h1,flush=True)
        if h1<h: return (r,B,N,h,h1)
'''
(work/"experiment.py").write_text(src)
print("workspace",work,flush=True)
exec(compile(src,"experiment.py","exec"))
for r in [(0,0,1,7),(0,1,3,11)]:
    hit=sweep(r,range(8,-1,-1))
    if hit:
        print("JUMP",hit)
        break
```
