```python
from functools import lru_cache
from math import comb
import numpy as np

P=65537

@lru_cache(None)
def comp(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comp(t-i,n-1))

def bump(x,j,s):
    return x[:j]+(x[j]+s,)+x[j+1:]

# Unrestricted coefficient polynomials homogeneous of degree d in v_0,v_1,v_2.
# Their output is homogeneous of degree d in u_0,u_1,u_2,h.
def model(K,d):
    ks=comp(K,4)
    gs=comp(d,3)
    ix={(k,g):i for i,(k,g) in enumerate((k,g) for k in ks for g in gs)}
    hh=[]
    for s in range(1,K+1):
        for a in comp(K-s,4):
            for l in range(d+1):
                for beta in comp(d-l,3):
                    js=range(3) if l else range(4)
                    hh.append([(ix[bump(a,j,s),bump(beta,j,l) if l else beta],
                                comb(beta[j]+l,l) if l else 1,j,a[j]) for j in js])
    mats=np.zeros((6,len(hh),len(ix)),dtype=np.int64)
    for i,row in enumerate(hh):
        for c,x,j,t in row:
            mats[0,i,c]=x
            mats[j+1,i,c]=x
            mats[5,i,c]=x*t
    return mats

def rref(A):
    U=A.copy()%P
    m,n=U.shape
    rows=list(range(m))
    pc=[]
    for c in range(n):
        i=len(pc)
        w=np.flatnonzero(U[i:,c])
        if not len(w): continue
        k=i+int(w[0])
        U[[i,k]]=U[[k,i]]
        rows[i],rows[k]=rows[k],rows[i]
        U[i]=U[i]*pow(int(U[i,c]),-1,P)%P
        v=U[:,c].copy()
        v[i]=0
        U=(U-v[:,None]*U[i])%P
        pc.append(c)
    return U,rows[:len(pc)],pc

def null(A):
    U,rows,C=rref(A)
    F=sorted(set(range(A.shape[1]))-set(C))
    V=np.zeros((A.shape[1],len(F)),dtype=np.int64)
    V[F,np.arange(len(F))]=1
    V[C]=(-U[:len(C),F])%P
    assert not np.any(A@V%P)
    return V,rows,C

def common_closure(A,B,V,rows,C):
    U,_,_=rref(np.concatenate((A[rows][:,C],np.eye(len(C),dtype=np.int64)),axis=1))
    L=np.zeros((A.shape[1],len(C)),dtype=np.int64)
    L[C]=U[:,len(C):]
    M=(-L@B[:,rows])%P
    Q=(A@M+B)%P
    X=V.copy()
    for _ in range(len(C)+1):
        if np.any(Q@X%P): return "needs mixed-parameter cancellations",X.shape[1]
        Y=np.concatenate([X,*((M@X)%P)],axis=1)
        _,ii,_=rref(Y.T)
        if len(ii)==X.shape[1]: return "common invariant span",len(ii)
        X=Y[:,ii]
    raise ArithmeticError

for K in (4,5):
    spaces=[]
    for d in (0,1,2,3):
        mats=model(K,d)
        V,rr,cc=null(mats[0])
        print("K,d",K,d,"reduced matrix",mats[0].shape,
              "rank mod 65537",len(cc),"nullity",V.shape[1],flush=True)
        if V.shape[1]:
            print("simultaneous direction test:",common_closure(mats[0],mats[1:],V,rr,cc),flush=True)
        spaces.append(V)
        if d in (2,3):
            b=d
            ks=comp(K,4)
            pp=(0,1,2,3)
            vals=[]
            for i,k in enumerate(ks):
                for v in comp(b,4):
                    if any(not x and y>z for x,y,z in zip(k,v,pp)): continue
                    vx=[]
                    for deg,W in enumerate(spaces):
                        gs=comp(deg,3)
                        ev=np.array([v[0]**g[0]*v[1]**g[1]*v[2]**g[2] for g in gs])
                        vx.extend(ev@W[i*len(gs):(i+1)*len(gs)]%P)
                    vals.append(vx)
            print("rank after restriction to smallest profile",b,K,len(rref(np.array(vals))[2]),flush=True)
```
