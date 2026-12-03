```python
import os
os.environ["OPENBLAS_NUM_THREADS"]="2"
os.environ["OMP_NUM_THREADS"]="2"
from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np

p=1009

@lru_cache(None)
def comp(n,d):
    if d<0: return ()
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(n-1,d-i))

@lru_cache(None)
def art(n,d):
    return tuple(b for b in comp(n,d) if all(x<=j for j,x in enumerate(b)))

def walls(n):
    ps=list(permutations(range(n)))
    ts=list(combinations_with_replacement(range(n),3))
    pi={a:i for i,a in enumerate(ps)}
    ix={t:i for i,t in enumerate(ts)}
    E={}; checks=[]; w=len(ts); N=w*len(ps)
    for i,a in enumerate(ps):
        for l,(v,z) in enumerate(zip(a,a[1:])):
            if v>z: continue
            j=pi[a[:l]+(z,v)+a[l+2:]]
            for t in combinations_with_replacement(range(n),2):
                k=ix[tuple(sorted(t+(v,)))]; h=ix[tuple(sorted(t+(z,)))]
                cols=(i*w+k,j*w+h,j*w+k,i*w+h)
                checks.append(cols)
                row=dict(zip(cols,(1,1,p-1,p-1)))
                while row:
                    c=max(row); b=row[c]
                    if c not in E:
                        inv=pow(b,-1,p)
                        E[c]={f:y*inv%p for f,y in row.items()}
                        break
                    for f,y in E[c].items():
                        e=(row.get(f,0)-b*y)%p
                        if e: row[f]=e
                        else: row.pop(f,None)
    free=sorted(set(range(N))-set(E)); h=len(free)
    H=np.zeros((N,h),dtype=np.int32)
    H[free,np.arange(h)]=1
    for c,row in sorted(E.items()):
        f=[j for j in row if j!=c]
        if f: H[c]=-(np.array([row[j] for j in f],dtype=np.int64)@H[f])%p
    Z=(H+p//2)%p-p//2
    for check in np.array_split(checks,10):
        a,b,c,d=check.T
        assert not (Z[a]+Z[b]-Z[c]-Z[d]).any()
    return np.array(ps),[tuple(t.count(j) for j in range(n)) for t in ts],H

def elim(M,kernel=False):
    M=np.ascontiguousarray(M,dtype=np.int32).copy()%p
    h,w=M.shape; C=[]; det=1
    for j in range(w):
        i=len(C); z=np.flatnonzero(M[i:,j])
        if not len(z): continue
        v=i+z[0]
        if v!=i: M[[i,v]]=M[[v,i]]
        a=int(M[i,j]); det=det*a%p
        M[i,j:]=M[i,j:]*pow(a,-1,p)%p
        z=i+1+np.flatnonzero(M[i+1:,j])
        if len(z): M[z,j:]=(M[z,j:]-M[z,j,None]*M[i,j:])%p
        C.append(j)
        if i+1==h: break
    if not kernel: return len(C),det
    F=sorted(set(range(w))-set(C))
    H=np.zeros((w,len(F)),dtype=np.int32)
    H[F,np.arange(len(F))]=1
    for i,j in reversed(list(enumerate(C))):
        H[j]=-(M[i,j+1:].astype(np.int64)@H[j+1:])%p
    return C,H,det

def mm(a,b):
    # Every integer dot product is < 2^53; binary64 BLAS is exact here.
    assert a.shape[1]*(p-1)**2 < 2**53
    return ((a.astype(np.float64)@b.astype(np.float64)).astype(np.int64)%p).astype(np.int32)

def run(n,zeros,ps,ts,H):
    r=(0,)*zeros+(1,)*(n-zeros)
    U=([20,45,45,27,10,4,1] if n==4 else
       [35,119,211,252,215,144,78,35,15,5,1])
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    G=H.copy(); caps=[]; piv=[]; cumul=[]
    for B,want in enumerate(U):
        unc=art(n,B)
        targets=[]
        for t in ts:
            h=tuple(max(0,(a-x+1)//2) for a,x in zip(t,r))
            targets.append([tuple(x+y for x,y in zip(c,h)) for c in art(n,B-sum(h))])
        bs=sorted(set(unc).union(*map(set,targets)))
        bi={b:i for i,b in enumerate(bs)}
        weights=np.empty((len(bs),len(ps)),dtype=np.int32)
        for i,b in enumerate(bs):
            x=np.array([1+r[j]+2*b[j] for j in range(n)],dtype=np.int64)
            xp=x[ps]
            a=np.ones(len(ps),dtype=np.int64)
            for col in inv[np.cumsum(xp,axis=1)].T: a=a*col%p
            weights[i]=a*int(np.prod(x,dtype=np.int64))%p
        Y=mm(weights,G.reshape(len(ps),-1)).reshape(len(bs),len(ts),-1)
        M=Y[[bi[b] for b in unc]].reshape(-1,G.shape[1])
        C,K,det=elim(M,True)
        assert len(C)==want,(r,B,len(C),want)
        cap=np.array([Y[bi[b],i,C] for i,L in enumerate(targets) for b in L],
                     dtype=np.int32).reshape(-1,len(C))
        rank,cdet=elim(cap)
        caps.append(rank); piv.append((det,cdet)); cumul.append(H.shape[1]-K.shape[1])
        G=mm(G,K)
    print("q=1 mod 1009, z,B starting at 0:",n,zeros,
          "cumulative unrestricted evaluation ranks",cumul,
          "physical projected increments",caps,"pivot products (layer,cap)",piv,flush=True)

for n,profiles in [(5,[3,1,2,4]),(4,[1,2,3])]:
    ps,ts,H=walls(n)
    for z in profiles: run(n,z,ps,ts,H)
```
