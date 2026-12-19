```python
import os
os.environ["OPENBLAS_NUM_THREADS"]=os.environ["OMP_NUM_THREADS"]="1"
from itertools import product
from functools import lru_cache, reduce
from fractions import Fraction
from collections import defaultdict, Counter
import math, time
import numpy as np
from scipy.optimize import linprog

clock=time.monotonic()
# Four straight factors, not restricted to two rows per factor. Remove
# determinant columns first, so each factor has at most three positive parts.
I=np.eye(6,dtype=int)
x,y,z,a,b,c=I; O=0*x
S=np.array([[O,O,O,O],[a,O,O,O],[x,a+b-x,O,O],
            [y,z,a+b+c-y-z,O],[O,O,O,O]])
V=np.diff(S,axis=0)
cols=np.array([V[i,:j].sum(0)-V[i+1,:j+1].sum(0)
               for i in range(3) for j in range(4)])
raw=np.vstack((V.reshape(-1,6),(S[:-1,:3]-S[1:,1:]).reshape(-1,6),cols,-a))
T=np.unique(raw[np.any(raw!=0,axis=1)],axis=0)
lookup={tuple(t):1<<i for i,t in enumerate(T)}
rb=np.array([lookup.get(tuple(t),0) for t in raw],np.uint64)
L=np.zeros((len(T),9),int); R=L.copy()
L[:,:3]=R[:,3:6]=T[:,:3]; L[:,6:]=T[:,3:]
R[:,6:]=T[:,3:]@np.array([[1,1,1],[0,0,-1],[0,-1,0]])
N,ix=np.unique(np.vstack((L,R)),axis=0,return_inverse=True)
ix=ix.ravel().tolist()

@lru_cache(None)
def translate(mask,right):
    return reduce(int.__or__,(1<<ix[i+right*len(T)] for i in range(len(T))
                               if mask>>i&1),0)

@lru_cache(maxsize=256)
def gt(B):
    # S[i] is the shape of the letters <=i of a straight SSYT of shape B.
    # Its weight gives the skew row lengths of the ordinary LR tableau.
    rows=[(v,u0,u1,t0,t1,t2)
          for t0 in range(B[1],B[0]+1) for t1 in range(B[2],B[1]+1)
          for t2 in range(B[3],B[2]+1) for u0 in range(t1,t0+1)
          for u1 in range(t2,t1+1) for v in range(u1,u0+1)]
    arr=np.array(rows,np.int16); h=len(rows)
    S=np.zeros((h,5,4),np.int16)
    S[:,1,0]=arr[:,0]; S[:,2,:2]=arr[:,1:3]; S[:,3,:3]=arr[:,3:]
    S[:,4,:]=B
    V=np.diff(S,axis=1)
    D=S[:,:-1,:3]-S[:,1:,1:]
    assert V.min()>=0 and D.min()>=0
    base=np.bitwise_or.reduce(np.where(V.reshape(h,16)==0,rb[:16],np.uint64(0)),axis=1)
    base|=np.bitwise_or.reduce(np.where(D.reshape(h,12)==0,rb[16:28],np.uint64(0)),axis=1)
    K=np.array([V[:,i+1,:j+1].sum(1)-V[:,i,:j].sum(1)
                for i in range(3) for j in range(4)]).T.reshape(h,3,4)
    threshold=K.max(2)
    extra=np.bitwise_or.reduce(np.where(K==threshold[:,:,None],rb[28:40].reshape(3,4),
                                         np.uint64(0)),axis=2)
    return V.sum(2).astype(np.int16),base,threshold.astype(np.int16),extra

@lru_cache(None)
def labels(n,d):
    return tuple((a,b,c,n-a-b-c) for a in range(d+1) for b in range(a+1)
                 for c in range(b+1) if 0<=n-a-b-c<=c)

def profiles(n,d,ls,by):
    lab=labels(n,d); p=(d+1)**np.arange(3,-1,-1); keys=np.array(lab)@p
    counts=[]; masks=[]; pairs=[]
    for i,B in enumerate(ls):
        if 2*sum(B)>n: break
        for j in by[n-sum(B)]:
            if j<i: continue
            A=ls[j]
            if A[1]+B[2]>d or A[2]+B[1]>d: continue
            w,base,t,extra=gt(B); gaps=-np.diff(A)
            ok=(w[:,0]+A[0]<=d)&np.all(t<=gaps,axis=1)
            if not np.any(ok): continue
            eta=w[ok]+np.array(A)
            key=eta@p; k=np.searchsorted(keys,key)
            assert np.all(keys[k]==key)
            mask=base[ok]|np.bitwise_or.reduce(np.where(t[ok]==gaps,extra[ok],np.uint64(0)),axis=1)
            mask|=np.where(eta[:,0]==d,rb[-1],np.uint64(0))
            count=np.bincount(k,minlength=len(lab)); order=np.argsort(k)
            off=np.cumsum(count)-count; M=np.zeros((len(lab),3),np.uint64)
            for s in range(3):
                use=count>s
                M[use,s]=mask[order[off[use]+s]]
            counts.append(count.clip(0,4)); masks.append(M); pairs.append((i,j))
    return (np.asarray(counts,np.uint8).reshape(-1,len(lab)),
            np.asarray(masks,np.uint64).reshape(-1,len(lab),3),
            np.array(pairs,int).reshape(-1,2))

@lru_cache(None)
def rank(mask):
    a=[list(map(int,N[i])) for i in range(len(N)) if mask>>i&1]; k=0
    for j in range(9):
        pivot=next((i for i in range(k,len(a)) if a[i][j]),None)
        if pivot is None: continue
        a[k],a[pivot]=a[pivot],a[k]
        for i in range(k+1,len(a)):
            q=a[i][j]
            if q:
                s=[a[k][j]*x-q*y for x,y in zip(a[i],a[k])]
                g=reduce(math.gcd,s) or 1
                a[i]=[x//g for x in s]
        k+=1
    return k

def ints(sol):
    v=[Fraction(float(x)).limit_denominator(10**6) for x in sol]
    den=math.lcm(*(x.denominator for x in v))
    return [int(den*x) for x in v]

@lru_cache(None)
def affine(mask):
    # Tangent cone at the barycentre of the three base points. First
    # certify forced equalities; then certify simultaneous strict relaxation.
    ids=[i for i in range(len(N)) if mask>>i&1]; h=len(ids)
    if not h: return 9
    A=N[ids]
    res=linprog(np.r_[-np.ones(h),np.zeros(h)],A_eq=np.hstack((A.T,A.T)),
                b_eq=np.zeros(9),bounds=[(0,1)]*h+[(0,None)]*h,method="highs")
    assert res.success
    q=ints(res.x[:h]+res.x[h:])
    assert min(q)>=0 and all(sum(x*int(y) for x,y in zip(q,col))==0 for col in A.T)
    pos=[i for i,x in zip(ids,q) if x]; rest=[i for i,x in zip(ids,q) if not x]
    rk=rank(sum(1<<i for i in pos))
    if rk!=rank(mask):
        z=linprog(np.zeros(9),A_eq=N[pos] if pos else None,
                  b_eq=np.zeros(len(pos)) if pos else None,
                  A_ub=-N[rest],b_ub=-np.ones(len(rest)),bounds=(None,None),method="highs")
        assert z.success
        v=ints(z.x)
        assert all(sum(x*int(y) for x,y in zip(v,N[i]))==0 for i in pos)
        assert all(sum(x*int(y) for x,y in zip(v,N[i]))>0 for i in rest)
    return 9-rk

def run(d):
    ls=sorted(((a,b,c,0) for a in range(d+1) for b in range(a+1)
               for c in range(b+1)),key=lambda t:(sum(t),t))
    by=defaultdict(list)
    for i,t in enumerate(ls): by[sum(t)].append(i)
    hist=Counter(); tested=0
    for n in range(2*d+1):
        A,U,P=profiles(n,d,ls,by)
        B,W,Q=profiles(4*d-n,d,ls,by) if n!=2*d else (A,U,P)
        l=labels(n,d); ix={x:i for i,x in enumerate(labels(4*d-n,d))}
        align=[ix[tuple(d-v for v in x[::-1])] for x in l]
        B=B[:,align]; W=W[:,align]; Bf=B.astype(float).T.copy()
        for k in range(0,len(P),64):
            # Sorted quadruples, two smallest factors on the left.
            valid=P[k:k+64,1,None]<=Q[None,:,0]; tested+=int(valid.sum())
            H=A[k:k+64].astype(float)@Bf
            assert 16*len(l)<2**53
            ii,jj=np.nonzero(valid&(H==3))
            for i,j in zip(ii+k,jj):
                g=np.flatnonzero((A[i]>0)&(B[j]>0))
                masks=[translate(int(u),0)|translate(int(v),1) for f in g
                       for u in U[i,f,:A[i,f]] for v in W[j,f,:B[j,f]]]
                assert len(masks)==3
                dim=affine(reduce(int.__and__,masks))
                interior=sum(rank(t)==9-dim for t in masks)
                if dim>2 or (dim==2 and interior):
                    print("CANDIDATE width, factors, channels, dimension, interior:",
                          d,[ls[s] for s in (*P[i],*Q[j])],
                          [(l[f],int(A[i,f]),int(B[j,f])) for f in g],dim,interior,flush=True)
                    return False
                assert dim in (1,2)
                hist[len(g),dim]+=1
        if time.monotonic()-clock>249:
            print("PARTIAL d,n completed, histogram",d,n,sorted(hist.items()),flush=True)
            return False
    print("straight d, sorted quadruples after pair support filter, (#labels,dimension) histogram,"
          " cumulative exact dimension certificates, seconds:",
          d,tested,sorted(hist.items()),affine.cache_info().currsize,round(time.monotonic()-clock,1),flush=True)
    return True

for d in range(1,21):
    if not run(d): break
```
