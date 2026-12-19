```python
import os, tempfile, time
from pathlib import Path
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
work = Path(tempfile.mkdtemp(prefix="lr4glue-"))
lib = r'''
import itertools
from functools import lru_cache
import numpy as np

perms = [(p, (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
         for p in itertools.permutations(range(4))]

@lru_cache(None)
def parts(n,w):
    return tuple((a,b,c,n-a-b-c)
                 for a in range(w+1) for b in range(a+1) for c in range(b+1)
                 if 0 <= n-a-b-c <= c)

def blocks(n,d,mode="connected"):
    out = []
    for r in itertools.product(range(1,d+1),repeat=3):
        t=n-sum(r)
        if not 1<=t<=d: continue
        r=r+(t,)
        ranges=[range(1,min(x,y)+1) for x,y in zip(r,r[1:])]
        if mode=="pairs": ranges[1]=(0,)
        if mode=="both": ranges[1]=range(min(r[1],r[2])+1)
        for o in itertools.product(*ranges):
            out.append((r,o))
    return out

def boundaries(block):
    r,o=block
    a=[0]*4
    for i in (2,1,0): a[i]=a[i+1]+r[i+1]-o[i]
    return tuple(a),tuple(x+y for x,y in zip(a,r))

@lru_cache(None)
def kostka(n,w):
    # Rows are sorted contents h; columns are Schur shapes eta.
    L=np.array(parts(n,w),dtype=np.int32)
    rho=np.array([3,2,1,0],dtype=np.int32)
    B=L+rho
    pref=np.cumsum(B,axis=1)[:,:3]
    D=3*(w+4)
    F=np.ones((D+1,D+1,D+1),dtype=np.int64)
    # Start with the three simple roots, then insert the other positive roots.
    for i in range(1,D+1): F[i,1:,:]+=F[i-1,:-1,:]
    for j in range(1,D+1): F[:,j,1:]+=F[:,j-1,:-1]
    for i in range(1,D+1): F[i,1:,1:]+=F[i-1,:-1,:-1]
    K=np.zeros((len(L),len(L)),dtype=np.int64)
    for p,s in perms:
        pref2=np.cumsum(B[:,p],axis=1)[:,:3]
        diff=pref2[None,:,:]-pref[:,None,:]
        ok=np.all(diff>=0,axis=2)
        x,y,z=diff[ok].T
        K[ok]+=s*F[x,y,z]
    assert np.min(K)>=0 and np.all(np.diag(K)==1)
    return K

def profiles(sh,d,m):
    # Jacobi-Trudi: each determinant monomial is a product of four h_j.
    # Its coefficient at s_eta is Kostka(eta, sorted(j)).
    n=m*sum(sh[0][0]); w=m*d
    L=np.asarray(parts(n,w),dtype=np.int64)
    K=kostka(n,w); power=(w+1)**np.arange(3,-1,-1,dtype=np.int64)
    keys=L@power
    assert np.all(keys[:-1]<keys[1:])
    ends=np.array([boundaries(b) for b in sh],dtype=np.int64)*m
    v=np.zeros((len(sh),len(L)),dtype=np.int32)
    assert 24*int(K.max()) < 2**31
    for p,s in perms:
        h=ends[:,1,:]-ends[:,0,p]+np.asarray(p)-np.arange(4)
        ids=np.flatnonzero(np.all((h>=0)&(h<=w),axis=1))
        if not len(ids): continue
        k=np.sort(h[ids],axis=1)[:,::-1]@power
        j=np.searchsorted(keys,k)
        assert np.all(keys[j]==k)
        v[ids]+=s*K[j].astype(np.int32)
    assert np.min(v)>=0
    return v

def align(n,d,m):
    ix={e:i for i,e in enumerate(parts(m*(4*d-n),m*d))}
    return [ix[tuple(m*d-x for x in e[::-1])] for e in parts(m*n,m*d)]

def unique_rows(a):
    a=np.ascontiguousarray(a)
    k=a.view(np.dtype((np.void,a.dtype.itemsize*a.shape[1]))).ravel()
    _,rep,inv,cnt=np.unique(k,return_index=True,return_inverse=True,return_counts=True)
    return rep,inv.ravel(),cnt

def groups(sh,d,right):
    a=profiles(sh,d,1); b=profiles(sh,d,2)
    if right:
        n=4*d-sum(sh[0][0])
        a=a[:,align(n,d,1)]; b=b[:,align(n,d,2)]
    # Clipping cannot change an H(1)=3 test or an H(2)<=6 test.
    ab=np.hstack((a.clip(0,4),b.clip(0,7))).astype(np.uint8)
    rep,inv,cnt=unique_rows(ab)
    return rep,cnt,ab[rep,:a.shape[1]],ab[rep,a.shape[1]:]

def details(P,Q,d,m):
    n=sum(P[0])
    x=profiles([P],d,m)[0]
    y=profiles([Q],d,m)[0][align(n,d,m)]
    return [(e,int(a),int(b)) for e,a,b in zip(parts(m*n,m*d),x,y) if a and b]

def screen(d,mode="connected"):
    n=2*d-1
    P=blocks(n,d,mode); Q=blocks(4*d-n,d,mode)
    ip,cp,A,U=groups(P,d,False); iq,cq,B,V=groups(Q,d,True)
    Af=A.astype(np.float64); Bt=B.astype(np.float64).T.copy()
    # Float64 GEMM here is exact: nonnegative integer products, sum <=16*len(labels).
    assert 16*A.shape[1]<2**53 and 49*U.shape[1]<2**16
    V=V.astype(np.uint16); U=U.astype(np.uint16)
    hist=np.zeros((4,8),dtype=np.int64); example=None
    for i0 in range(0,len(ip),64):
        H=Af[i0:i0+64]@Bt
        for ii,row in enumerate(H):
            i=i0+ii
            js=np.flatnonzero(row==3)
            if not len(js): continue
            k=np.count_nonzero(B[js][:,A[i]>0],axis=1)
            h=(V[js]@U[i]).clip(0,7)
            np.add.at(hist,(k,h),cp[i]*cq[js])
            bad=np.flatnonzero((h!=5)&(h!=6))
            mixed=np.flatnonzero(k==2)
            if len(bad) or (example is None and len(mixed)):
                j=js[(bad if len(bad) else mixed)[0]]
                p,q=P[ip[i]],Q[iq[j]]
                example=(p,q,details(p,q,d,1),details(p,q,d,2))
                if len(bad):
                    print("DISCREPANCY",d,example,flush=True)
                    return True
    print("d,mode,block counts,profile counts:",d,mode,(len(P),len(Q)),(len(ip),len(iq)))
    print("hist (number of positive base labels,H2):",
          {(k,h):int(hist[k,h]) for k,h in zip(*hist.nonzero())})
    print("mixed example (row lengths,adjacent overlaps), then (eta,left,right):",example,flush=True)
    return False
'''
(work/"glue.py").write_text(lib)
print("workspace",work,flush=True)
exec(lib)
# Straight skew shapes give a single Schur coefficient at the shape itself.
z=((4,3,2,2),(3,2,2))
for m in (1,2):
    v=profiles([z],6,m)[0]
    assert v.sum()==1 and v[parts(11*m,6*m).index(tuple(m*x for x in z[0]))]==1
start=time.monotonic()
for d in range(6,10):
    if screen(d): break
    print("elapsed",round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>210: break
```
