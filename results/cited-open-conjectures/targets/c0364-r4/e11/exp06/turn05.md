```python
import os
os.environ["OPENBLAS_NUM_THREADS"]=os.environ["OMP_NUM_THREADS"]="1"
import itertools as it, math, time
from functools import lru_cache, reduce
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

clock=time.monotonic()
@lru_cache(None)
def labels(n,d):
    return tuple((a,b,c,n-a-b-c) for a in range(d+1) for b in range(a+1)
                 for c in range(b+1) if 0<=n-a-b-c<=c)

I=np.eye(14,dtype=np.int64)
x,y,z,a,b,c=I[:6]; r=I[6:10]; o=I[10:13]; d=I[13]; O=0*x
S=np.array([[O,O,O,O],[r[0],O,O,O],[x,sum(r[:2])-x,O,O],
            [y,z,sum(r[:3])-y-z,O],[a,b,c,sum(r)-a-b-c]])
V=np.diff(S,axis=0)
eq=[*V.reshape(-1,14),*(S[:-1,:3]-S[1:,1:]).reshape(-1,14),d-a]
for i in range(3):
    for j in range(4):
        eq.append(r[i+1]-o[i]+V[i,:j].sum(0)-V[i+1,:j+1].sum(0))
E=np.array(sorted({tuple(e) for e in eq if np.any(e[:6])}))
bits=np.uint64(1)<<np.arange(len(E),dtype=np.uint64)
ALL=np.bitwise_or.reduce(bits)
L=np.zeros((len(E),9),dtype=np.int64); R=L.copy()
L[:,:3]=R[:,3:6]=E[:,:3]; L[:,6:]=E[:,3:6]
R[:,6:]=E[:,3:6]@np.array([[1,1,1],[0,0,-1],[0,-1,0]])
N,ix=np.unique(np.vstack((L,R)),axis=0,return_inverse=True)
ix=ix.ravel().tolist()

@lru_cache(None)
def translate(t,side):
    return reduce(int.__or__,(1<<ix[i+side*len(E)] for i in range(len(E)) if t>>i&1),0)

def walk(r,d):
    def rec(i,old,coords):
        if i==4:
            yield coords+old[:3]
            return
        for tail in it.product(*(range(old[j-1]-old[j]+1) for j in (1,2,3))):
            a=r[i]-sum(tail)
            if a<0 or a+old[0]>d: continue
            new=tuple(u+v for u,v in zip(old,(a,)+tail))
            yield from rec(i+1,new,coords+(new[:i] if i<3 else ()))
    return list(rec(1,(r[0],0,0,0),()))

def blocks(n,d):
    labs=labels(n,d); li={e[:3]:i for i,e in enumerate(labs)}
    A=[]; T=[]; sh=[]; wt=[]
    for p in it.product(range(d+1),repeat=3):
        r=p+(n-sum(p),)
        if not 0<=r[3]<=d: continue
        k=sum(x>0 for x in r)
        if any(r[k:]) or r[:k]>r[:k][::-1]: continue
        coords=walk(r,d)
        if not coords: continue
        lab=np.array([li[c[-3:]] for c in coords])
        slack=np.asarray(coords)@E[:,:6].T+np.array(r+(0,0,0,d))@E[:,6:].T
        for o in it.product(*(range(1+min(r[i:i+2])) for i in range(3))):
            t=o[:max(k-1,0)]
            if r[:k]==r[:k][::-1] and t>t[::-1]: continue
            v=slack+np.array(o)@E[:,10:13].T
            ok=np.all(v>=0,axis=1); ids=lab[ok]
            A.append(np.bincount(ids,minlength=len(labs)).clip(0,4))
            tight=np.full(len(labs),ALL)
            np.bitwise_and.at(tight,ids,(v[ok]==0).astype(np.uint64)@bits)
            T.append(tight); sh.append((r,o))
            wt.append(1 if r[:k]==r[:k][::-1] and t==t[::-1] else 2)
    return np.array(A,np.uint8),np.array(T),sh,np.array(wt)

perms=[(p,(-1)**sum(p[i]>p[j] for i,j in it.combinations(range(4),2)))
       for p in it.permutations(range(4))]
def doubled(sh,d):
    w=2*d; n=2*sum(sh[0][0]); labs=np.array(labels(n,w))
    B=labs+np.arange(3,-1,-1); pref=np.cumsum(B,axis=1)[:,:3]
    D=3*(w+4)
    F=np.ones((D+1,)*3,dtype=np.int64)
    for i in range(1,D+1): F[i,1:,:]+=F[i-1,:-1,:]
    for i in range(1,D+1): F[:,i,1:]+=F[:,i-1,:-1]
    for i in range(1,D+1): F[i,1:,1:]+=F[i-1,:-1,:-1]
    K=np.zeros((len(B),len(B)),np.int64)
    for p,s in perms:
        diff=np.cumsum(B[:,p],axis=1)[None,:,:3]-pref[:,None,:]
        ok=np.all(diff>=0,axis=2)
        K[ok]+=s*F[tuple(diff[ok].T)]
    assert np.min(K)>=0 and np.all(K.diagonal()==1)
    r=np.array([b[0] for b in sh]); o=np.array([b[1] for b in sh])
    al=np.zeros_like(r)
    for i in (2,1,0): al[:,i]=al[:,i+1]+r[:,i+1]-o[:,i]
    power=(w+1)**np.arange(3,-1,-1); keys=labs@power
    out=np.zeros((len(sh),len(labs)),np.int32)
    assert 24*int(K.max())<2**31
    for p,s in perms:
        h=2*(r+al-al[:,p])+np.array(p)-np.arange(4)
        ids=np.flatnonzero(np.all((h>=0)&(h<=w),axis=1))
        key=np.sort(h[ids])[:,::-1]@power
        j=np.searchsorted(keys,key)
        assert np.all(keys[j]==key)
        out[ids]+=s*K[j].astype(np.int32)
    assert np.min(out)>=0
    return out.clip(0,7).astype(np.uint16)

def align(n,d):
    ix={e:i for i,e in enumerate(labels(4*d-n,d))}
    return [ix[tuple(d-x for x in e[::-1])] for e in labels(n,d)]

@lru_cache(None)
def rank(ids):
    a=[list(map(int,N[i])) for i in ids]; k=0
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

def certify(mask):
    ids=[i for i in range(len(N)) if mask>>i&1]; a=N[ids]; h=len(ids)
    res=linprog(np.r_[-np.ones(h),np.zeros(h)],A_eq=np.hstack((a.T,a.T)),
                b_eq=np.zeros(9),bounds=[(0,1)]*h+[(0,None)]*h,method="highs")
    assert res.success
    q=[Fraction(float(x)).limit_denominator(10**6) for x in res.x[:h]+res.x[h:]]
    den=math.lcm(*(x.denominator for x in q)); q=[int(x*den) for x in q]
    assert min(q)>=0 and all(sum(x*int(y) for x,y in zip(q,col))==0 for col in a.T)
    ids=tuple(i for i,x in zip(ids,q) if x)
    return rank(ids),sum(1<<i for i in ids)

covers=[]; done=set()
def run(d,n):
    A,T,P,wp=blocks(n,d)
    B,S,Q,wq=blocks(4*d-n,d) if n!=2*d else (A,T,P,wp)
    U=doubled(P,d); V=U if P is Q else doubled(Q,d)
    B=B[:,align(n,d)]; S=S[:,align(n,d)]; V=V[:,align(2*n,2*d)]
    assert 49*U.shape[1]<65536 and 16*A.shape[1]<2**53
    Bf=B.astype(float).T.copy()
    stats=Counter(); masks={}
    for k in range(0,len(P),48):
        X=A[k:k+48].astype(float)@Bf
        for i,h in enumerate(X,k):
            js=np.flatnonzero(h==3)
            if not len(js): continue
            active=(B[js]>0)&(A[i]>0)
            t=np.bitwise_and.reduce(np.where(active,T[i],ALL),axis=1)
            s=np.bitwise_and.reduce(np.where(active,S[js],ALL),axis=1)
            h2=(V[js]@U[i]).clip(0,7)
            k1=np.sum(active,axis=1)
            bad=np.flatnonzero((h2!=5)&(h2!=6))
            if len(bad):
                b=bad[0]; print("H2 DISCREPANCY",d,n,P[i],Q[js[b]],int(h2[b]),flush=True)
                raise SystemExit
            for j in (1,2,3):
                for h in (5,6):
                    stats[j,h]+=int(wp[i]*wq[js[(h2==h)&(k1==j)]].sum())
            # Most pairs of raw masks repeat; aggregate before translating.
            pairs=(t<<np.uint64(len(E)))|s
            for f,idx in zip(*np.unique(pairs,return_index=True)):
                f=int(f); key=translate(f>>len(E),0)|translate(f&int(ALL),1)
                if key not in done and key not in masks: masks[key]=(i,js[idx])
    for key in sorted(masks,key=int.bit_count):
        if not any(c&key==c for c in covers):
            rk,c=certify(key)
            if rk<7:
                i,j=masks[key]
                print("DIMENSION CANDIDATE",d,n,rk,P[i],Q[j],flush=True)
                raise SystemExit
            covers.append(c)
    done.update(masks)
    return int(wp.sum())*int(wq.sum()),stats

for d in range(6,10):
    stats=Counter(); tested=0
    for n in range(2*d,-1,-1):
        a,b=run(d,n); tested+=a; stats.update(b)
        if time.monotonic()-clock>254 and n:
            print("PARTIAL d, inclusive n range, tested, histogram",d,(n,2*d),tested,sorted(stats.items()),flush=True)
            raise SystemExit
    print("ALL SPLITS d, tested normalized oriented pairs (smaller area first; tied areas ordered),"
          " histogram by (#base labels,H2), cumulative rank certificates and masks, seconds:",
          d,tested,sorted(stats.items()),len(covers),len(done),round(time.monotonic()-clock,1),flush=True)
```
