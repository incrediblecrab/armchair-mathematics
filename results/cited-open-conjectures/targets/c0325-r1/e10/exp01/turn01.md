```python
from pathlib import Path
from tempfile import mkdtemp
import os, sys

work = Path(mkdtemp(prefix="weighted_bmy_", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from functools import lru_cache
from math import comb
from itertools import product
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def parts(n,hi):
    if n == 0:
        return ((),)
    return tuple((k,)+q for k in range(min(n,hi),0,-1)
                 for q in parts(n-k,k))

@lru_cache(None)
def secants(pairs,hi):
    if not pairs:
        return ((),)
    return tuple((k,)+q for k in range(2,hi+1) if C(k,2)<=pairs
                 for q in secants(pairs-C(k,2),k))

def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for off in secants(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(off)<m or sum(off)>n*(m-2):
                continue
            sizes=[k for k in p+off if k>=2]
            L=max(sizes)
            if sum(C(k-1,2) for k in sizes)-C(L-1,2)>C(n-L,2):
                continue
            # At any point of a pencil group of size h, the off-pencil
            # secants must cover n-h same-color points with <=m-2 owners.
            good=True
            for h in set(p):
                target=n-h
                ds=[k-1 for k in off if k-1<=target]
                dp=[0]+[1000]*target
                for d in ds:
                    for j in range(target,d-1,-1):
                        dp[j]=min(dp[j],dp[j-d]+1)
                if dp[target]>m-2:
                    good=False
                    break
            if good:
                out.append((p,off))
    return out

def raw(h,kind):
    if h<2: return 0
    if kind=='M': return 3-h
    return {2:4,3:3,4:0}.get(h,4*(4-h))

def line_score(N,h,kind,tight):
    if h<2: return 0
    f=raw(h,kind)
    if 2*h<=N+1: return f
    d=N-h
    rhs=3 if kind=='M' else 4*N
    unit,loss=(1,2) if kind=='M' else (4,5)
    lower=f+unit*h*d-loss*C(d,2)
    exceptional=(d==0 if kind=='M' else d<=2)
    if exceptional or (tight and lower>rhs):
        # For H at d=2, both possible incidences of the two exterior
        # points satisfy ordinary H (N>=6). The bound suffices as well.
        return f-(lower-rhs if tight or lower<rhs else 0)
    return f

def make_arrays(a,b,P,Q,tight=True):
    types=[(0,1,1)]
    for n,flip in [(a,False),(b,True)]:
        for k in range(1,n+1):
            types.append((1,0,k) if flip else (1,k,0))
            if k>=2: types.append((0,1,k) if flip else (0,k,1))
    idx={t:i for i,t in enumerate(types)}
    def hist(profs,flip):
        arr=np.zeros((len(profs),len(types)),dtype=np.int64)
        for i,(p,off) in enumerate(profs):
            for k in p: arr[i,idx[(1,0,k) if flip else (1,k,0)]]+=1
            for k in off: arr[i,idx[(0,1,k) if flip else (0,k,1)]]+=1
            arr[i,0]=-sum(off)
        return arr
    A,B=hist(P,False),hist(Q,True)
    base=np.zeros(len(types),dtype=np.int64); base[0]=a*b
    keys=[]; columns=[]; bounds=[]
    for s,i,j in product(range(2),range(a+1),range(b+1)):
        N=s+i+j
        for kind in ('M','H'):
            if N<(3 if kind=='M' else 6): continue
            D=C(a,i)*C(b,j)
            scores=[line_score(N,h,kind,tight) for h in range(N+1)]
            col=[]
            for e,r,u in types:
                total=0
                for x in range(min(i,r)+1):
                    nr=C(r,x)*C(a-r,i-x)
                    if nr:
                        for y in range(min(j,u)+1):
                            total+=nr*C(u,y)*C(b-u,j-y)*scores[e*s+x+y]
                col.append(total)
            keys.append((s,i,j,kind))
            columns.append(col); bounds.append(D*(3 if kind=='M' else 4*N))
    M=np.array(columns,dtype=np.int64).T
    return A@M,B@M,base@M-np.array(bounds),keys

def surviving_pairs(a,b,P,Q,tight=True):
    A,B,K,keys=make_arrays(a,b,P,Q,tight)
    ii=np.arange(len(P)); jj=np.arange(len(Q))
    # Independent pruning by best possible contribution of the other color.
    while len(ii) and len(jj):
        old=(len(ii),len(jj))
        ii=ii[np.all(A[ii]+B[jj].max(axis=0)+K>=0,axis=1)]
        if len(ii): jj=jj[np.all(B[jj]+A[ii].max(axis=0)+K>=0,axis=1)]
        if old==(len(ii),len(jj)): break
    if not len(ii) or not len(jj):
        return np.empty((0,2),dtype=np.int32)
    offsA=np.array([sum(off) for _,off in P])
    offsB=np.array([sum(off) for _,off in Q])
    mA,mB=A[ii].min(axis=0),B[jj].min(axis=0)
    active=np.flatnonzero(mA+mB+K<0)
    # Choose selective columns first; use only integer arithmetic for decisions.
    probeI=ii[::max(1,len(ii)//32)]
    probeJ=jj[::max(1,len(jj)//32)]
    select=np.sum(A[probeI,None,:]+B[None,probeJ,:]+K<0,axis=(0,1))
    active=active[np.argsort(-select[active],kind="stable")]
    ans=[]
    for i in ii:
        js=jj[offsA[i]+offsB[jj]<=a*b]
        if P[i][0][0]==1:
            js=js[np.fromiter((Q[j][0][0]>1 for j in js),dtype=bool,count=len(js))]
        for start in range(0,len(active),12):
            if not len(js): break
            sk=active[start:start+12]
            ok=np.all(B[np.ix_(js,sk)]>=-K[sk]-A[i,sk],axis=1)
            js=js[ok]
        if len(js):
            ans.append(np.column_stack((np.full(len(js),i),js)))
    return np.vstack(ans).astype(np.int32) if ans else np.empty((0,2),dtype=np.int32)
'''
(work/"screen.py").write_text(src)
sys.path.insert(0,str(work))
from screen import profiles, surviving_pairs
import pickle
for a,b in [(7,12),(8,11),(9,10)]:
    P,Q=profiles(a,b),profiles(b,a)
    print("sizes",a,b,"one-color profiles",len(P),len(Q),flush=True)
    S=surviving_pairs(a,b,P,Q)
    print("after integer averaged Melchior/Hirzebruch and long-line bounds",
          len(S),"participating one-color profiles",
          len(set(S[:,0])),len(set(S[:,1])),flush=True)
    with (work/f"s{a}.pkl").open("wb") as f:
        pickle.dump((a,b,P,Q,S),f)
    if len(S):
        i,j=S[0]
        print("first pair (pencil group sizes, off-pencil majority sizes):",
              P[i],Q[j],flush=True)
```
