```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import time, importlib.util
from itertools import product, combinations
from functools import lru_cache
import numpy as np

p = 1009
print("flint:", bool(importlib.util.find_spec("flint")), flush=True)

@lru_cache(None)
def comp(n, d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+a for i in range(d+1) for a in comp(n-1,d-i))

def bump(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:]

@lru_cache(None)
def coords(n):
    W = [(a,b,c) for a,b in combinations(range(n),2) for c in (a,b)]
    W += [w for a,b,c in combinations(range(n),3) for w in ((a,b,c),(a,c,b))]
    I = {w:i for i,w in enumerate(W)}
    T = {}
    for a,b,c in product(range(n), repeat=3):
        i,j = sorted((a,b))
        s = 1 if a<b else -1
        T[a,b,c] = (() if a==b else
                    ((I[c,j,i],s),(I[c,i,j],-s)) if c<i else
                    ((I[i,j,c],s),))
    for a,b,c in T:
        z = np.zeros(len(W),int)
        for word,sgn in [((a,b,c),1),((a,c,b),-1),((b,c,a),1)]:
            for h,t in T[word]: z[h]+=sgn*t
        assert not z.any()
    return W,T

def elim(A, kernel=False):
    # All floating operations are on exact integers: each dot sums at
    # most 330 products below 1009^2 in a kernel solve, 32 in a Schur update.
    A=np.asarray(A,dtype=np.float64,order="C") % p
    nc=A.shape[1]; piv=[]; pieces=[]
    for l in range(0,nc,32):
        if not len(A): break
        t=min(32,nc-l)
        E=A[:,:t].astype(np.int32)
        used=np.zeros(len(A),bool); Y=[]; J=[]
        for h in range(t):
            nz=np.flatnonzero((~used)&(E[:,h]!=0))
            if not len(nz): continue
            y=int(nz[0]); used[y]=True; Y.append(y); J.append(h)
            if h+1<t:
                row=E[y,h+1:]*pow(int(E[y,h]),-1,p)%p
                E[:,h+1:]=(E[:,h+1:]-E[:,h,None]*row)%p
        if not J:
            A=A[:,t:]; continue
        C=A[Y].copy()
        for i,h in enumerate(J):
            v=(C[i]*pow(int(C[i,h]),-1,p))%p
            C=(C-C[:,h,None]*v)%p
            C[i]=v
        assert np.array_equal(C[:,J],np.eye(len(J)))
        piv.extend(l+h for h in J)
        if kernel: pieces.append((l,J,C))
        R=A[~used]
        A=(R[:,t:]-R[:,J]@C[:,t:])%p
    if not kernel: return len(piv)
    F=sorted(set(range(nc))-set(piv))
    K=np.zeros((nc,len(F)))
    K[F,np.arange(len(F))]=1
    for l,J,C in reversed(pieces):
        K[[l+h for h in J]]=(-C@K[l:])%p
    return K.astype(np.int32)

@lru_cache(maxsize=600)
def pure(n,L,u,v):
    C=comp(n,L); I={a:i for i,a in enumerate(C)}
    A=np.zeros((sum(len(comp(n,L-k)) for k in range(1,L+1)),len(C)),np.int32)
    i=0
    for k in range(1,L+1):
        for b in comp(n,L-k):
            for j in range(n): A[i,I[bump(b,j,k)]]=(u[j]+v*b[j])%p
            i+=1
    K=elim(A,True)
    assert not np.any((A@K)%p)
    return I,K

def screen(r,m,B,q,allrows=False):
    n=len(r); W,T=coords(n); v=m*q%p; u=tuple((1+q*x)%p for x in r)
    blocks=[]; D=N=0
    for w in W:
        s=tuple(int(w.count(j)>r[j]) for j in range(n))
        I,K=pure(n,B-sum(s),tuple((x+v*y)%p for x,y in zip(u,s)),v)
        pos={tuple(x+y for x,y in zip(a,s)):i for a,i in I.items()}
        blocks.append((pos,K,slice(D,D+K.shape[1])))
        D+=K.shape[1]; N+=len(K)
    masks=range(1,8) if allrows else (1,5)
    rows=[]
    for k in range(1,B+1):
        for b in comp(n,B-k):
            targets=[bump(b,j,k) for j in range(n)]
            cap=[r[j]+m*b[j] for j in range(n)]
            wt=[(u[j]+v*b[j])%p for j in range(n)]
            for mask in masks:
                keep=[i for i in range(3) if not(mask>>i&1)]
                for rem in product(range(n),repeat=len(keep)):
                    if any(rem.count(j)>cap[j] for j in rem): continue
                    a=np.zeros(D,np.int32); w=[0,0,0]
                    for i,h in zip(keep,rem): w[i]=h
                    for j in range(n):
                        for i in range(3):
                            if mask>>i&1: w[i]=j
                        for h,z in T[tuple(w)]:
                            pos,K,sl=blocks[h]
                            a[sl]+=z*wt[j]*K[pos[targets[j]]]
                    a%=p
                    if a.any(): rows.append(a)
    A=np.asarray(rows,np.int32).reshape(len(rows),D)
    return N,D,D-elim(A)

start=time.monotonic()
for n,profiles in [
    (4,[(0,1,2,2),(0,0,1,2),(0,1,1,2),(0,0,0,1),(0,1,1,1),
        (0,0,2,2),(0,2,2,2),(1,1,2,2)]),
    (5,[(0,0,1,2,2),(0,1,1,2,2),(0,1,2,2,2),(0,0,0,1,2)])]:
    for r in profiles:
        dirs=[[],[],[]]
        actual=tuple(x if x<2 else (3+13*j) for j,x in enumerate(r))
        for B in range(3,7+(n==5)):
            if time.monotonic()-start>235:
                print("time guard; partial",n,r,dirs,flush=True)
                raise SystemExit
            s=[screen(r,3,B,0),screen(r,3,B,17),screen(actual,97,B,83)]
            if (r,B)==((0,1,2,2),3):
                for args,expected in zip([(r,3,B,0),(r,3,B,17),(actual,97,B,83)],s):
                    assert screen(*args,allrows=True)==expected
            for d,x in zip(dirs,s): d.append(x)
            if len(set(s))>1: print("difference:",r,actual,B,s,flush=True)
        print("profile",r,"lift",actual,"classical (columns,pure-null,full-null)",dirs[0],
              "deformed full-null",[[x[2] for x in d] for d in dirs[1:]],
              "elapsed",round(time.monotonic()-start,1),flush=True)
```
