```python
import itertools as it
import time
from functools import lru_cache
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

p = 101
tic = time.monotonic()

@lru_cache(None)
def comp(d,n):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+h for i in range(d+1) for h in comp(d-i,n-1))

@lru_cache(None)
def ix(d,n):
    return {a:i for i,a in enumerate(comp(d,n))}

def add(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

def shift(r,c):
    return tuple(int(y>x) for x,y in zip(r,c))

@lru_cache(None)
def H(n,d):
    vs=[v for v in it.product(*(range(i+1) for i in range(n)))
        if sum(v)==n*(n-1)//2-d]
    A=np.zeros((len(comp(d,n)),len(vs)),np.int32)
    for a in it.permutations(range(n)):
        s=(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
        for j,v in enumerate(vs):
            b=tuple(x-y for x,y in zip(a,v))
            if min(b)>=0: A[ix(d,n)[b],j]=s
    return A

def ker(A):
    A=A.copy()%p
    m,n=A.shape
    piv=[]
    for j in range(n):
        i=len(piv)
        if i==m: break
        nz=np.flatnonzero(A[i:,j])
        if not len(nz): continue
        ii=i+int(nz[0])
        if i!=ii: A[[i,ii]]=A[[ii,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        sel=np.flatnonzero(A[:,j])
        sel=sel[sel!=i]
        A[sel,j:]=(A[sel,j:]-A[sel,j,None]*A[i,j:])%p
        piv.append(j)
    free=np.setdiff1d(np.arange(n),piv).astype(int)
    K=np.zeros((n,len(free)),np.int32)
    K[free,np.arange(len(free))]=1
    K[piv,:]=-A[:len(piv),free]%p
    return K

def block(r,B):
    n=len(r); w=0; bl={}
    for c in comp(2,n):
        s=shift(r,c); d=B-sum(s); A=H(n,d)
        bl[c]=(s,d,A,slice(w,w+A.shape[1]))
        w+=A.shape[1]
    rows=[]
    for k in range(1,min(n,B)+1):
        for t in (1,2):
            for z in comp(2-t,n):
                sz=shift(r,z)
                for g in comp(B-k-sum(sz),n):
                    if any(x>i for i,x in enumerate(g)): continue
                    a=tuple(x+y for x,y in zip(g,sz))
                    v=np.zeros(w,np.int32)
                    for j in range(n):
                        s,d,A,sl=bl[add(z,j,t)]
                        if A.shape[1]:
                            b=tuple(x-y for x,y in zip(add(a,j,k),s))
                            v[sl]+=A[ix(d,n)[b]]
                    if np.any(v): rows.append(v)
    return bl,np.stack(rows) if rows else np.zeros((0,w),np.int32)

def exact_rank(A):
    dd={i:{int(j):ZZ(int(row[j])) for j in np.flatnonzero(row)}
        for i,row in enumerate(A)}
    return DomainMatrix.from_dod(dd,A.shape,ZZ).rank()

def chamber_dim(n):
    # Constant angular moment functionals on permutation chambers;
    # across an adjacent ij wall the jump kills (y_i-y_j)*y_h for each h.
    perm=list(it.permutations(range(n))); I={v:i for i,v in enumerate(perm)}
    cs=comp(2,n); cix=ix(2,n); w=len(cs)
    dd={}
    for i,v in enumerate(perm):
        for l in range(n-1):
            a,b=v[l:l+2]
            if a>b: continue
            j=I[v[:l]+(b,a)+v[l+2:]]
            for z in comp(1,n):
                g=cix[add(z,a,1)]; h=cix[add(z,b,1)]
                dd[len(dd)]={i*w+g:ZZ(1),i*w+h:ZZ(-1),
                              j*w+g:ZZ(-1),j*w+h:ZZ(1)}
    shape=(len(dd),len(perm)*w)
    rank=DomainMatrix.from_dod(dd,shape,ZZ).rank()
    print("chamber",n,"shape",shape,"rank_Q",rank,"nullity",shape[1]-rank,
          "sec",round(time.monotonic()-tic,1),flush=True)
    return shape[1]-rank

for n in (4,5):
    dh=chamber_dim(n)
    # First test whether restriction from the all-feasible two-mark system
    # surjects on the classical kernel for every 0/1/large profile.
    profiles=list(it.combinations_with_replacement(range(3),n))
    gaps={r:[] for r in profiles}; full=[]
    for B in range(n*(n-1)//2+2,-1,-1):
        bl,A=block((2,)*n,B)
        K=ker(A)
        assert A.shape[1]-K.shape[1]==exact_rank(A)
        full.append(K.shape[1])
        values={c:(h@K[sl,:])%p for c,(_,d,h,sl) in bl.items()}
        for r in profiles:
            br,Ar=block(r,B)
            bound=ker(Ar).shape[1]
            rr=[]
            for c,(s,d,h,sl) in br.items():
                for g in comp(d,n):
                    if any(x>i for i,x in enumerate(g)): continue
                    b=tuple(x+y for x,y in zip(g,s))
                    rr.append(values[c][ix(B,n)[b]])
            cols=K.shape[1]
            restriction=np.stack(rr) if rr else np.zeros((0,cols),np.int32)
            projected=cols-ker(restriction).shape[1]
            assert projected<=bound
            if projected<bound: gaps[r].append((B,bound-projected))
        print("degree",n,B,"unrestricted_nullity",full[-1],
              "sec",round(time.monotonic()-tic,1),flush=True)
    print("total",n,sum(full),"chamber",dh,"restriction gaps",
          {r:a for r,a in gaps.items() if a},flush=True)
```
