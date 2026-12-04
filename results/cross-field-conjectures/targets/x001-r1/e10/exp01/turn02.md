```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import math, time
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

H = 1 << 40
start = time.monotonic()
fs0 = [(1,0),(3,4),(7,24),(12,5),(4,3),(20,21),(24,7)]
fs1 = [(40,9),(5,12),(15,8),(9,40),(21,20),(24,7),(35,12)]

def data(A,B,fs):
    g = A*A+B*B
    U,V,rows,cols = [],[],[],[]
    for i,j in fs:
        h = i*i+j*j
        p,q = (i,j),(-j,i)
        x,y = A*A*i*i+B*B*j*j,A*A*j*j+B*B*i*i
        for sign in (1,-1):
            U.append((np.sqrt(x)*np.array(p)+sign*np.sqrt(y)*np.array(q))/(h*np.sqrt(g)))
            rows.append((p,q,h,x,y,sign))
        for v,z in ((p,x),(q,y)):
            V.append(np.array([A*v[0],B*v[1]])/np.sqrt(z))
            cols.append((v,z))
    cb = []
    for p,q,h,x,y,sg in rows:
        for v,z in cols:
            lo=hi=0
            for w,s,rad in ((p,1,x),(q,sg,y)):
                coef=s*(A*A*w[0]*v[0]+B*B*w[1]*v[1])
                n=math.isqrt(H*H*rad//z)
                a,b=coef*n,coef*(n+int(n*n*z != H*H*rad))
                lo+=min(a,b)
                hi+=max(a,b)
            cb.append((F(lo,H*h*g),F(hi,H*h*g)))
    C=np.array([float((l+h)/2) for l,h in cb])
    return np.array(U),np.array(V),C,cb

def thresholds(rows):
    a=np.arctan2(rows[:,1],rows[:,0])
    cuts=np.sort((a+np.pi/2)%np.pi)
    mid=(cuts+np.r_[cuts[1:],cuts[0]+np.pi])/2
    ss=np.where(np.cos(mid[:,None]-a)>0,1,-1)
    return {tuple(s*s[-1]) for s in ss}

def pricing(D,S,eq):
    f=S@D
    return (np.where(eq,S[:,::2]*f[:,::2]+abs(f[:,1::2]),
                            S[:,::2]*f[:,1::2]+abs(f[:,::2]))).sum(axis=1)

def run(k,A,B,fs,name):
    N=2*k
    U,V,C,cb=data(A,B,fs)
    Q=np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep=np.ones(N*N,bool)
    keep[(np.arange(k)*2+1)*(N+1)]=False
    c=(C-Q/2)[keep]
    S=(1-2*((np.arange(1<<(N-1))[:,None]>>np.arange(N))&1))
    eq=(S[:,::2]==S[:,1::2])
    Sf=S.astype(float)
    groups=[thresholds(U),thresholds(V)]
    for it in range(24):
        keys=[(side,s) for side,gs in enumerate(groups) for s in sorted(gs)]
        G=len(keys)
        # One group represents all 2^k free partners via their k conditional means.
        P=np.zeros((G,k+1,N,N),np.int8)
        for h,(side,ss) in enumerate(keys):
            s=np.array(ss,np.int8)
            equal=s[::2]==s[1::2]
            fixed=2*np.arange(k)+(~equal)
            free=2*np.arange(k)+equal
            P[h,0][:,fixed]=np.outer(s,s[::2])
            for j,f in enumerate(free):
                P[h,1+j,:,f]=s
            if side:
                P[h]=P[h].transpose(0,2,1).copy()
        X=P.reshape(G,k+1,-1)[:,:,keep].astype(float)
        X[:,0,:]-=Q[keep]/2
        E=sparse.csc_matrix(np.column_stack((-c,X.reshape(G*(k+1),-1).T)))
        block=np.zeros((2*k,k+1))
        block[:,0]=-1
        block[:k,1:]=np.eye(k)
        block[k:,1:]=-np.eye(k)
        I=sparse.kron(sparse.eye(G),block,format='csr')
        T=sparse.hstack([sparse.csr_matrix((2*k*G,1)),I])
        mass=np.zeros(1+G*(k+1))
        mass[1::k+1]=1
        T=sparse.vstack([mass[None,:],T],format='csc')
        r=linprog(np.r_[-1.,np.zeros(G*(k+1))],A_eq=E,b_eq=np.zeros(len(c)),
                  A_ub=T,b_ub=np.r_[1.,np.zeros(2*k*G)],
                  bounds=[(0,None)]+([(0,None)]+[(None,None)]*k)*G,
                  method='highs-ds',options={'time_limit':15.})
        if not r.success:
            print("LP stopped",k,A,B,name,it,r.message,flush=True)
            return
        w=r.x[1:].reshape(G,k+1)
        m=np.floor(np.maximum(w[:,0],0)*H).astype(np.int64)
        if sum(m)>H:
            m[m.argmax()]-=sum(m)-H
        t=np.clip(np.rint(w[:,1:]*H).astype(np.int64),-m[:,None],m[:,None])
        coeff=np.column_stack([m,t])
        z=2*(coeff.ravel()@P.reshape(G*(k+1),-1).astype(np.int64))-int(sum(m))*Q
        ell=F(round(H*r.x[0]),H)
        err=max(abs(ell*(b-F(int(q),2))-F(int(zz),2*H))
                for zz,q,bb in zip(z,Q,cb) for b in bb)
        L=math.floor((1<<28)*ell/(1+2*N*N*err))
        if L >= 1<<28:
            print("LOCAL",name,k,(A,B),"radial numerator",L,"/268435456",
                  "groups used",np.count_nonzero(m),"round",it,flush=True)
            return
        D=np.zeros(N*N)
        D[keep]=r.eqlin.marginals
        D=D.reshape(N,N)
        val=pricing(D,Sf,eq)
        if (C@D.ravel())>val.max()+1e-10:
            for den in (16,256,4096,65536,1<<22,1<<30):
                J=np.rint(D*den).astype(np.int64)
                gamma=int(pricing(J,S,eq).max())
                lb=sum(int(a)*(lo if a>=0 else hi) for a,(lo,hi) in zip(J.ravel(),cb))
                if lb>gamma:
                    print("SEPARATOR",name,k,A,B,fs,"gamma",gamma,"gap >=",lb-gamma,
                          "D",J.tolist(),flush=True)
                    return
        old=G
        for side,ratings in enumerate((val,pricing(D.T,Sf,eq))):
            threshold=-r.ineqlin.marginals[0]+np.dot(D.ravel(),Q/2)
            count=0
            for i in np.argsort(-ratings,kind="stable"):
                if ratings[i]<threshold+1e-9:
                    break
                ss=tuple(S[i])
                if ss not in groups[side]:
                    groups[side].add(ss)
                    count+=1
                    if count==max(6,k+2):
                        break
        if sum(map(len,groups))==old or time.monotonic()-start>265:
            break
    print("UNRESOLVED",name,k,(A,B),L,"/268435456",it,flush=True)

for k,A,B,fs,name in [
    (5,4,3,fs0,"I"),(6,4,3,fs0,"I"),(7,4,3,fs0,"I"),
    (7,5,1,fs0,"I"),(7,2,1,fs1,"II"),(6,16,1,fs1,"II"),
    (7,8,7,fs1,"II"),(5,32,1,fs1,"II"),(4,3,1,fs1,"II"),(3,8,7,fs1,"II")]:
    if time.monotonic()-start>265:
        break
    run(k,A,B,fs[:k],name)
```
