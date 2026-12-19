```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools as it, math, time
from functools import lru_cache, reduce
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
@lru_cache(None)
def labels(n,d):
    return tuple((a,b,c,n-a-b-c) for a in range(d+1) for b in range(a+1)
                 for c in range(b+1) if 0<=n-a-b-c<=c)

def inequalities():
    I=np.eye(14,dtype=np.int64)
    x,y,z,a,b,c=I[:6]; r=I[6:10]; o=I[10:13]; d=I[13]; O=0*x
    S=np.array([[O,O,O,O],[r[0],O,O,O],[x,sum(r[:2])-x,O,O],
                [y,z,sum(r[:3])-y-z,O],[a,b,c,sum(r)-a-b-c]])
    V=np.diff(S,axis=0)
    eq=[*V.reshape(-1,14),*(S[:-1,:3]-S[1:,1:]).reshape(-1,14),d-a]
    for i in range(3):
        for j in range(4):
            eq.append(r[i+1]-o[i]+V[i,:j].sum(0)-V[i+1,:j+1].sum(0))
    return np.array(sorted({tuple(e) for e in eq if np.any(e[:6])}))
E=inequalities()
bits=np.left_shift(np.uint64(1),np.arange(len(E),dtype=np.uint64))
ALL=np.bitwise_or.reduce(bits)
L=np.zeros((len(E),9),dtype=np.int64); R=L.copy()
L[:,:3]=R[:,3:6]=E[:,:3]; L[:,6:]=E[:,3:6]
R[:,6:]=E[:,3:6]@np.array([[1,1,1],[0,0,-1],[0,-1,0]])
N,ix=np.unique(np.vstack((L,R)),axis=0,return_inverse=True)
ix=ix.ravel().tolist()

@lru_cache(None)
def translate(mask,right):
    return reduce(int.__or__,(1<<ix[i+right*len(E)] for i in range(len(E)) if mask>>i&1),0)

def paths(r,d):
    def rec(i,old,coords):
        if i==4:
            yield coords+old[:3]
            return
        for tail in it.product(*(range(old[j-1]-old[j]+1) for j in (1,2,3))):
            a=r[i]-sum(tail)
            if a<0 or a+old[0]>d: continue
            new=tuple(u+v for u,v in zip(old,(a,)+tail))
            yield from rec(i+1,new,coords+(new[:i] if i in (1,2) else ()))
    return list(rec(1,(r[0],0,0,0),()))

def blocks(n,d):
    labs=labels(n,d); li={e[:3]:i for i,e in enumerate(labs)}
    A=[]; T=[]; shapes=[]; weights=[]
    for p in it.product(range(1,d+1),repeat=3):
        r=p+(n-sum(p),)
        if not 1<=r[3]<=d or r>r[::-1]: continue
        coords=paths(r,d)
        if not coords: continue
        lab=np.array([li[c[-3:]] for c in coords])
        slack=np.asarray(coords)@E[:,:6].T+np.array(r+(0,0,0,d))@E[:,6:].T
        for o in it.product(*(range(int(i!=1),1+min(r[i:i+2])) for i in range(3))):
            if r==r[::-1] and o>o[::-1]: continue
            v=slack+np.array(o)@E[:,10:13].T
            ok=np.all(v>=0,axis=1); k=lab[ok]
            A.append(np.bincount(k,minlength=len(labs)).clip(0,4))
            tight=np.full(len(labs),ALL)
            np.bitwise_and.at(tight,k,(v[ok]==0).astype(np.uint64)@bits)
            T.append(tight); shapes.append((r,o))
            weights.append(1 if (r,o)==(r[::-1],o[::-1]) else 2)
    return np.array(A,dtype=np.uint8),np.array(T),shapes,np.array(weights)

def primitive_int(sol):
    q=[Fraction(float(x)).limit_denominator(10**6) for x in sol]
    den=math.lcm(*(x.denominator for x in q))
    return [int(den*x) for x in q]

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

@lru_cache(None)
def certify(mask):
    ids=[i for i in range(len(N)) if mask>>i&1]; a=N[ids]; h=len(ids)
    # lambda=u+v. Only u is capped. By homogeneity, all rows that occur
    # in any nonnegative dependence can achieve u_i=1 simultaneously.
    res=linprog(np.r_[-np.ones(h),np.zeros(h)],A_eq=np.hstack((a.T,a.T)),
                b_eq=np.zeros(9),bounds=[(0,1)]*h+[(0,None)]*h,method="highs")
    assert res.success
    q=primitive_int(res.x[:h]+res.x[h:])
    assert min(q)>=0 and all(sum(x*int(y) for x,y in zip(q,col))==0 for col in a.T)
    pos=tuple(i for i,x in zip(ids,q) if x)
    rk=rank(pos); cert=sum(1<<i for i in pos)
    if rk<7:
        # Independent exact lower bound on dimension: exhibit a tangent
        # vector strictly relaxing every non-forced tight inequality.
        rest=[i for i in ids if not cert>>i&1]
        z=linprog(np.zeros(9),A_eq=N[list(pos)] if pos else None,
                  b_eq=np.zeros(len(pos)) if pos else None,
                  A_ub=-N[rest] if rest else None,b_ub=-np.ones(len(rest)) if rest else None,
                  bounds=(None,None),method="highs")
        assert z.success
        v=primitive_int(z.x)
        assert all(sum(x*int(y) for x,y in zip(v,N[i]))==0 for i in pos)
        assert all(sum(x*int(y) for x,y in zip(v,N[i]))>0 for i in rest)
        print("LOW RANK EXACT",rk,"dual rows",pos,"primal tangent",v,flush=True)
    return rk,cert

def explicit(P,Q,d,m):
    def points(sh):
        r,o=(tuple(m*x for x in t) for t in sh)
        coords=np.array(paths(r,m*d),dtype=np.int64)
        slack=coords@E[:,:6].T+np.array(r+o+(m*d,))@E[:,6:].T
        return Counter(tuple(c[-3:])+(sum(r)-sum(c[-3:]),)
                       for c in coords[np.all(slack>=0,axis=1)].tolist())
    p=points(P); q=points(Q)
    ch=[(e,v,q[f]) for e,v in sorted(p.items())
        if q[f:=tuple(m*d-x for x in e[::-1])]]
    return sum(a*b for e,a,b in ch),ch

covers=[]
def run(d,n):
    A,T,P,wp=blocks(n,d); B,S,Q,wq=blocks(4*d-n,d)
    eq={e:i for i,e in enumerate(labels(4*d-n,d))}
    jx=[eq[tuple(d-x for x in e[::-1])] for e in labels(n,d)]
    B=B[:,jx]; S=S[:,jx]; Bf=B.astype(float).T.copy()
    masks={}; total=0; weighted=0
    for k in range(0,len(P),48):
        X=A[k:k+48].astype(float)@Bf
        for i,h in enumerate(X,k):
            js=np.flatnonzero(h==3)
            if not len(js): continue
            active=(B[js]>0)&(A[i]>0)
            t=np.bitwise_and.reduce(np.where(active,T[i],ALL),axis=1)
            s=np.bitwise_and.reduce(np.where(active,S[js],ALL),axis=1)
            total+=len(js); weighted+=int(wp[i]*wq[js].sum())
            for j,u,v in zip(js.tolist(),t.tolist(),s.tolist()):
                key=translate(u,False)|translate(v,True)
                if key not in masks: masks[key]=(i,j)
    new=0
    for key in sorted(masks,key=int.bit_count):
        if any(c&key==c for c in covers): continue
        rk,c=certify(key)
        if rk<7:
            i,j=masks[key]
            print("REBUILD",d,n,P[i],Q[j],flush=True)
            for m in range(1,5):
                h,ch=explicit(P[i],Q[j],d,m)
                print("scale,total,channels",m,h,ch,flush=True)
                if h not in (2*m+1,math.comb(m+2,2)): break
            return False
        covers.append(c); new+=1
    print("d,n,weighted hits,reduced hits,masks,new rank>=7 certificates,seconds:",
          d,n,weighted,total,len(masks),new,round(time.monotonic()-start,1),flush=True)
    return True

for d in range(6,10):
    if not run(d,2*d-1): break
else:
    for d in range(6,10):
        for n in range(2*d,3,-1):
            if n==2*d-1: continue
            if time.monotonic()-start>235 or not run(d,n): raise SystemExit
```
