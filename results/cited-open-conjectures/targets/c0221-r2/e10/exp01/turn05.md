```python
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key]="1"
from itertools import permutations
from functools import lru_cache
from collections import defaultdict
from math import comb
from time import monotonic
import importlib.util
import numpy as np
from scipy.sparse import coo_matrix

p=65537
r=(0,0,0,1,2)
per=[z+(3,4) for z in permutations(range(3))]
sign=[(-1)**sum(z[i]>z[j] for i in range(3) for j in range(i+1,3)) for z in per]

@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def bound(d,w):
    if len(w)==1:
        if 0<=d<=w[0]: yield (d,)
        return
    for i in range(max(0,d-sum(w[1:])),min(d,w[0])+1):
        for u in bound(d-i,w[1:]): yield (i,)+u

def wt(k): return tuple(x+3*y for x,y in zip(r,k))
def inc(u,j,d): return u[:j]+(u[j]+d,)+u[j+1:]
def perm(u,z): return tuple(u[i] for i in z)
def good(w,u):
    a=b=0
    for x,y in zip(w,u):
        b+=y
        if b>a: return False
        a+=x-y
    return True

def sparse(entries,shape):
    i,j,v=zip(*entries) if entries else ([],[],[])
    return coo_matrix((np.array(v,np.int64),(i,j)),shape=shape).tocsr()

def matrices(N,t):
    K=(N-3)//3
    mon=[(k,u) for k in comp(K,5) for u in bound(t,wt(k))]
    ix={z:i for i,z in enumerate(mon)}
    hw=[(k,u) for k,u in mon if good(wt(k),u)]
    ent=[]
    for j,(k,u) in enumerate(hw):
        w=wt(k)
        top=[i for i in range(5) for _ in range(w[i]-u[i])]
        bot=[i for i in range(5) for _ in range(u[i])]
        pol={(0,)*5:1}
        for a,b in zip(top,bot):
            f=defaultdict(int)
            for v,c in pol.items():
                f[inc(v,b,1)]+=c
                f[inc(v,a,1)]-=c
            pol={v:c for v,c in f.items() if c}
        ent.extend((ix[k,v],j,c) for v,c in pol.items())
    H=sparse(ent,(len(mon),len(hw)))
    ops=[]; nrows=0
    for s in range(1,K+1):
        d=3*s
        for a in comp(K-s,5):
            w=wt(a)
            for out in bound(t,w+(d,)):
                if not good(w+(d,),out): continue
                v,h=out[:-1],out[-1]
                for j in range(5):
                    c=ix[inc(a,j,s),inc(v,j,h)]
                    z=comb(w[j]-v[j]+d-h,d-h)*comb(v[j]+h,h)
                    ops.append((nrows,c,z,w[j]*z))
                nrows+=1
    A=sparse([(i,j,v) for i,j,v,w in ops],(nrows,len(mon)))
    B=sparse([(i,j,w) for i,j,v,w in ops],A.shape)
    hrows=[ix[z] for z in hw]
    pp=[H[[ix[perm(k,z),perm(u,z)] for k,u in mon],:] for z in per]
    for name,co in [('triv',[1]*6),('sign',sign),
                    ('std',[3*int(z[:3] in ((0,1,2),(1,0,2)))-1 for z in per])]:
        S=sum((v*x for v,x in zip(co,pp)),0).tocsr()
        C=S[hrows,:].tocsc()
        piv={}; keep=[]
        for j in range(C.shape[1]):
            l,h=C.indptr[j:j+2]
            v={int(k):int(c)%p for k,c in zip(C.indices[l:h],C.data[l:h]) if int(c)%p}
            while v:
                k=min(v)
                if k not in piv:
                    c=pow(v[k],-1,p)
                    piv[k]={i:c*w%p for i,w in v.items()}
                    keep.append(j)
                    break
                c=v[k]
                for i,w in piv[k].items():
                    z=(v.get(i,0)-c*w)%p
                    if z: v[i]=z
                    else: v.pop(i,None)
        S=S[:,keep]
        a=(A@S).toarray()
        b=(B@S).toarray()
        z=np.any(a!=0,axis=1)|np.any(b!=0,axis=1)
        yield name,a[z],b[z]

def profile(a):
    a=a.copy()%p
    order=np.arange(len(a)); J=[]; d=0; det=1
    for j in range(a.shape[1]):
        h=np.flatnonzero(a[d:,j])
        if not len(h): continue
        i=d+h[0]
        if i!=d:
            a[[d,i]]=a[[i,d]]
            order[[d,i]]=order[[i,d]]
        det=det*int(a[d,j])%p
        z=a[d,j:]*pow(int(a[d,j]),-1,p)%p
        h=d+1+np.flatnonzero(a[d+1:,j])
        if len(h): a[h,j:]=(a[h,j:]-a[h,j,None]*z)%p
        J.append(j);d+=1
    return order[:d],np.array(J,dtype=int),det

def solve(M,V):
    n=len(M)
    X=np.column_stack((M,V))%p
    for j in range(n):
        X[j,j:]=X[j,j:]*pow(int(X[j,j]),-1,p)%p
        h=np.flatnonzero(X[:,j]);h=h[h!=j]
        X[h,j:]=(X[h,j:]-X[h,j,None]*X[j,j:])%p
    return X[:,n:]

def mm(A,B):
    assert A.shape[1]*p**2 < 2**53
    return ((A.astype(float)@B.astype(float)).astype(np.int64))%p

def pencil(a,b):
    I,J,det=profile(a)
    F=np.setdiff1d(np.arange(a.shape[1]),J)
    f=len(F);n=a.shape[1]
    if not f: return (n,0,0,True,det)
    R=solve(a[np.ix_(I,J)],-np.column_stack((a[np.ix_(I,F)],b[I])))
    Z=np.zeros((n,f),np.int64);Z[F]=np.eye(f,dtype=np.int64);Z[J]=R[:,:f]
    assert not np.any(mm(a%p,Z))
    L=R[:,f:]
    U=[]; piv=[]; V=Z
    while V.shape[1]:
        new=[]
        for col in V.T:
            v=col.copy()
            for h,z in zip(piv,U):
                if v[h]: v=(v-v[h]*z)%p
            nz=np.flatnonzero(v)
            if len(nz):
                h=nz[0];v=v*pow(int(v[h]),-1,p)%p
                piv.append(h);U.append(v);new.append(v)
        if not new: break
        V=np.zeros((n,len(new)),np.int64)
        V[J]=mm(L,np.array(new).T)
    U=np.array(U).T
    V=mm(L,U)
    ok=not np.any((mm(a[:,J]%p,V)+mm(b%p,U))%p)
    return n,f,len(piv),ok,det

print("exact-arithmetic modules:",[(m,importlib.util.find_spec(m) is not None) for m in ("gmpy2","flint","sage")],flush=True)
for N,target in ((15,156),(18,108)):
    total=0
    for t in range(N//2+1):
        st=monotonic(); row=[]
        for name,a,b in matrices(N,t):
            z=pencil(a,b);row.append((name,*z))
            total+=z[1]*(2 if name=="std" else 1)
        print("N,t; (sector,cols,classical nullity,lift-span dim,all-row lift mod 65537,pivot det); cumulative; secs",
              N,t,row,total,round(monotonic()-st,2),flush=True)
        if total==target: break
    assert total==target
```
