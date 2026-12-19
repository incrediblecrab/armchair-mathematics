```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools as it, math, time
from functools import lru_cache, reduce
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
@lru_cache(None)
def labels(n,d):
    return tuple((a,b,c,n-a-b-c) for a in range(d+1) for b in range(a+1)
                 for c in range(b+1) if 0<=n-a-b-c<=c)

def system():
    # Coordinates: first cumulative content at row 2; first two at row 3;
    # first three final contents; four row lengths; three overlaps; width.
    I=np.eye(14,dtype=np.int64)
    x,y,z,a,b,c=I[:6]; r=I[6:10]; o=I[10:13]; d=I[13]; O=0*x
    S=np.array([[O,O,O,O],[r[0],O,O,O],[x,sum(r[:2])-x,O,O],
                [y,z,sum(r[:3])-y-z,O],[a,b,c,sum(r)-a-b-c]])
    V=np.diff(S,axis=0)
    E=[*V.reshape(-1,14),*(S[:-1,:3]-S[1:,1:]).reshape(-1,14),d-a]
    for i in range(3):
        for j in range(4):
            E.append(r[i+1]-o[i]+V[i,:j].sum(0)-V[i+1,:j+1].sum(0))
    return np.array(sorted({tuple(e) for e in E if np.any(e[:6])}))
E=system()
bits=np.left_shift(np.uint64(1),np.arange(len(E),dtype=np.uint64))
ALL=np.bitwise_or.reduce(bits)
# Impose complementary labels on the two systems; only slopes matter here.
L=np.zeros((len(E),9),dtype=np.int64); R=L.copy()
L[:,:3]=R[:,3:6]=E[:,:3]; L[:,6:]=E[:,3:6]
R[:,6:]=E[:,3:6]@np.array([[1,1,1],[0,0,-1],[0,-1,0]])
N=np.vstack((L,R))
print("nonconstant inequalities per block",len(E),flush=True)

def paths(r,d):
    def extend(i,old,coords):
        if i==4:
            yield coords+old[:3]
            return
        for tail in it.product(*(range(old[j-1]-old[j]+1) for j in (1,2,3))):
            a=r[i]-sum(tail)
            if a<0 or a+old[0]>d: continue
            new=tuple(u+v for u,v in zip(old,(a,)+tail))
            yield from extend(i+1,new,coords+(new[:i] if i in (1,2) else ()))
    return list(extend(1,(r[0],0,0,0),()))

def blocks(n,d):
    labs=labels(n,d); li={e[:3]:i for i,e in enumerate(labs)}
    A=[]; T=[]; shapes=[]; weights=[]
    for p in it.product(range(1,d+1),repeat=3):
        r=p+(n-sum(p),)
        if not 1<=r[3]<=d or r>r[::-1]: continue
        coords=paths(r,d)
        if not coords: continue
        ix=np.array([li[c[-3:]] for c in coords])
        slack=np.asarray(coords)@E[:,:6].T+np.array(r+(0,0,0,d))@E[:,6:].T
        for o in it.product(*(range(int(i!=1),1+min(r[i:i+2])) for i in range(3))):
            if r==r[::-1] and o>o[::-1]: continue
            v=slack+np.array(o)@E[:,10:13].T
            ok=np.all(v>=0,axis=1)
            k=ix[ok]
            A.append(np.bincount(k,minlength=len(labs)).clip(0,4))
            tight=np.full(len(labs),ALL)
            np.bitwise_and.at(tight,k,(v[ok]==0).astype(np.uint64)@bits)
            T.append(tight); shapes.append((r,o))
            weights.append(1 if (r,o)==(r[::-1],o[::-1]) else 2)
    return np.array(A,dtype=np.uint8),np.array(T),shapes,np.array(weights)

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
    r=np.array([t[0] for t in sh]); o=np.array([t[1] for t in sh])
    al=np.zeros_like(r)
    for i in (2,1,0): al[:,i]=al[:,i+1]+r[:,i+1]-o[:,i]
    power=(w+1)**np.arange(3,-1,-1); keys=labs@power
    out=np.zeros((len(sh),len(labs)),np.int32)
    assert 24*int(K.max())<2**31
    for p,s in perms:
        h=2*(r+al-al[:,p])+np.array(p)-np.arange(4)
        ids=np.flatnonzero(np.all((h>=0)&(h<=w),axis=1))
        j=np.searchsorted(keys,np.sort(h[ids])[:,::-1]@power)
        out[ids]+=s*K[j].astype(np.int32)
    assert np.min(out)>=0
    return out.clip(0,7).astype(np.uint16)

def align(n,d):
    idx={e:i for i,e in enumerate(labels(4*d-n,d))}
    return [idx[tuple(d-x for x in e[::-1])] for e in labels(n,d)]

@lru_cache(None)
def rank(rows):
    a=[list(map(int,N[i])) for i in rows]; k=0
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
    ids=[i for i in range(len(N)) if mask>>i&1]
    # Only use the LP to propose a nonnegative dependence. Exact arithmetic
    # verifies it, hence each row with positive multiplier is forced tight.
    a=N[ids]
    sol=linprog(-np.ones(len(ids)),A_eq=a.T,b_eq=np.zeros(9),
                bounds=(0,1),method="highs")
    assert sol.success
    q=[Fraction(float(x)).limit_denominator(100000) for x in sol.x]
    assert all(x>=0 for x in q)
    den=math.lcm(*(x.denominator for x in q))
    mult=[int(den*x) for x in q]
    assert all(sum(x*int(y) for x,y in zip(mult,col))==0 for col in a.T)
    pos=tuple(i for i,x in zip(ids,mult) if x)
    return rank(pos),sum(1<<i for i in pos)

def run(d):
    n=2*d-1
    A,T,P,wp=blocks(n,d); B,S,Q,wq=blocks(4*d-n,d)
    B=B[:,align(n,d)]; S=S[:,align(n,d)]
    U=doubled(P,d); V=doubled(Q,d)[:,align(2*n,2*d)]
    assert 49*U.shape[1]<65536
    Bf=B.astype(float).T.copy()
    stats=Counter(); masks={}; total=0
    for k in range(0,len(P),48):
        X=A[k:k+48].astype(float)@Bf
        for i,h in enumerate(X,k):
            js=np.flatnonzero(h==3)
            if not len(js): continue
            active=(B[js]>0)&(A[i]>0)
            t=np.bitwise_and.reduce(np.where(active,T[i],ALL),axis=1)
            s=np.bitwise_and.reduce(np.where(active,S[js],ALL),axis=1)
            h2=(V[js]@U[i]).clip(0,7)
            for hj in (5,6):
                ok=h2==hj
                stats[hj]+=int(wp[i]*wq[js[ok]].sum())
            bad=np.flatnonzero((h2!=5)&(h2!=6))
            if len(bad):
                b=bad[0]; print("H2 DISCREPANCY",d,P[i],Q[js[b]],int(h2[b]),flush=True)
                return False
            total+=len(js)
            for b,(u,v) in enumerate(zip(t.tolist(),s.tolist())):
                key=u|(v<<len(E))
                if key not in masks: masks[key]=(i,js[b])
    print("d, oriented blocks, H2 histogram, symmetry-reduced hits, distinct tight masks, seconds",
          d,(sum(wp),sum(wq)),dict(stats),total,len(masks),round(time.monotonic()-start,1),flush=True)
    # Checking inclusion-minimal masks first allows one certificate to cover
    # many masks: all supersets still force the same seven equalities.
    certs=[]; unresolved=[]; used=0
    for key in sorted(masks,key=int.bit_count):
        if any(c&key==c for c in certs): continue
        rk,c=certify(key); used+=1
        if rk>=7: certs.append(c)
        else:
            i,j=masks[key]
            unresolved.append((rk,P[i],Q[j]))
    print("d, LP certificates checked, covering certificates, unresolved masks, sample, seconds",
          d,used,len(certs),len(unresolved),unresolved[:2],round(time.monotonic()-start,1),flush=True)
    return True

for d in (6,7,8,9):
    if time.monotonic()-start>140 or not run(d): break
```
