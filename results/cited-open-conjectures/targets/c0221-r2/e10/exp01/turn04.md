```python
from functools import lru_cache
from itertools import permutations
from math import comb
from collections import defaultdict
from time import monotonic
import importlib.util
import numpy as np
from scipy.sparse import coo_matrix
from threadpoolctl import threadpool_limits

threadpool_limits(1)
P=65537
r=(0,0,0,1,2)
perms=[p+(3,4) for p in permutations(range(3))]
sgn=[(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) for p in perms]

@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def bounded(d,w):
    if len(w)==1:
        if 0<=d<=w[0]: yield (d,)
        return
    for i in range(max(0,d-sum(w[1:])),min(d,w[0])+1):
        for u in bounded(d-i,w[1:]): yield (i,)+u

def wt(k): return tuple(a+3*b for a,b in zip(r,k))
def perm(v,p): return tuple(v[i] for i in p)
def inc(v,j,h): return v[:j]+(v[j]+h,)+v[j+1:]

def good(w,u):
    top=bot=0
    for x,y in zip(w,u):
        bot+=y
        if bot>top: return False
        top+=x-y
    return True

def sparse(entries,shape):
    i,j,v=zip(*entries) if entries else ([],[],[])
    return coo_matrix((np.array(v,np.int64),(i,j)),shape=shape).tocsr()

def matrices(N,t):
    K=(N-3)//3
    mon=[(k,u) for k in comp(K,5) for u in bounded(t,wt(k))]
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
    ops=[]
    i=0
    for s in range(1,K+1):
        d=3*s
        for a in comp(K-s,5):
            w=wt(a)
            for out in bounded(t,w+(d,)):
                if not good(w+(d,),out): continue
                v,h=out[:-1],out[-1]
                for j in range(5):
                    c=ix[inc(a,j,s),inc(v,j,h)]
                    z=comb(w[j]-v[j]+d-h,d-h)*comb(v[j]+h,h)
                    ops.append((i,c,z,w[j]*z))
                i+=1
    A=sparse([(i,j,v) for i,j,v,w in ops],(i,len(mon)))
    B=sparse([(i,j,w) for i,j,v,w in ops],A.shape)
    hrows=[ix[z] for z in hw]
    pp=[]
    for p in perms:
        pp.append(H[[ix[perm(k,p),perm(u,p)] for k,u in mon],:])
    for name,co in [('triv',[1]*6),('sign',sgn),
                    ('std',[3*int(p[:3] in ((0,1,2),(1,0,2)))-1 for p in perms])]:
        S=sum((v*x for v,x in zip(co,pp)),0).tocsr()
        C=S[hrows,:].tocsc()
        piv={}; keep=[]
        for j in range(C.shape[1]):
            l,h=C.indptr[j:j+2]
            v={int(k):int(c)%P for k,c in zip(C.indices[l:h],C.data[l:h]) if int(c)%P}
            while v:
                k=min(v)
                if k not in piv:
                    c=pow(v[k],-1,P)
                    piv[k]={i:c*w%P for i,w in v.items()}
                    keep.append(j)
                    break
                c=v[k]
                for i,w in piv[k].items():
                    z=(v.get(i,0)-c*w)%P
                    if z: v[i]=z
                    else: v.pop(i,None)
        S=S[:,keep]
        a=(A@S).toarray()
        b=(B@S).toarray()
        z=np.any(a!=0,axis=1)|np.any(b!=0,axis=1)
        yield name,a[z],b[z]

def profile(a):
    a=a.copy()%P
    order=np.arange(len(a)); J=[]; d=0
    for j in range(a.shape[1]):
        h=np.flatnonzero(a[d:,j])
        if not len(h): continue
        i=d+h[0]
        if i!=d:
            a[[d,i]]=a[[i,d]]
            order[[d,i]]=order[[i,d]]
        z=a[d,j:]*pow(int(a[d,j]),-1,P)%P
        h=d+1+np.flatnonzero(a[d+1:,j])
        if len(h): a[h,j:]=(a[h,j:]-a[h,j,None]*z)%P
        J.append(j);d+=1
    return order[:d],np.array(J,dtype=int)

def solve(M,V):
    n=len(M)
    X=np.column_stack((M,V))%P
    for j in range(n):
        X[j,j:]=X[j,j:]*pow(int(X[j,j]),-1,P)%P
        h=np.flatnonzero(X[:,j]);h=h[h!=j]
        X[h,j:]=(X[h,j:]-X[h,j,None]*X[j,j:])%P
    return X[:,n:]

def mm(A,B):
    return (A.astype(float)@B.astype(float)).astype(np.int64)%P

def pencil(a,b):
    I,J=profile(a)
    F=np.setdiff1d(np.arange(a.shape[1]),J)
    f=len(F);n=a.shape[1]
    if not f: return (n,0,0,True)
    R=solve(a[np.ix_(I,J)],-np.column_stack((a[np.ix_(I,F)],b[I])))
    Z=np.zeros((n,f),np.int64);Z[F]=np.eye(f,dtype=np.int64);Z[J]=R[:,:f]
    assert not np.any(mm(a%P,Z))
    L=R[:,f:]
    U=[]; piv=[]; V=Z
    while V.shape[1]:
        new=[]
        for col in V.T:
            v=col.copy()
            for h,z in zip(piv,U):
                if v[h]: v=(v-v[h]*z)%P
            nz=np.flatnonzero(v)
            if len(nz):
                h=nz[0];v=v*pow(int(v[h]),-1,P)%P
                piv.append(h);U.append(v);new.append(v)
        if not new: break
        V=np.zeros((n,len(new)),np.int64)
        V[J]=mm(L,np.array(new).T)
    U=np.array(U).T
    V=mm(L,U)
    ok=not np.any((mm(a[:,J]%P,V)+mm(b%P,U))%P)
    return n,f,len(piv),ok

print("exact-arithmetic modules:",[(m,importlib.util.find_spec(m) is not None) for m in ("gmpy2","flint","sage")],flush=True)
for N,target in ((15,156),(18,108)):
    total=0
    for t in range(N//2+1):
        st=monotonic(); row=[]
        for name,a,b in matrices(N,t):
            z=pencil(a,b);row.append((name,*z))
            total+=z[1]*(2 if name=="std" else 1)
        print("N,t; (sector,cols,classical nullity,lift-span dim,all-row lift mod 65537); cumulative; secs",
              N,t,row,total,round(monotonic()-st,2),flush=True)
        if total==target: break
    assert total==target
```
