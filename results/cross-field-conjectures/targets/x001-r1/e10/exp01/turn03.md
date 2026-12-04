```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import math, time
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start = time.monotonic()
H = 1 << 49
R = 1 << 36

def instance(A,B,frames):
    g=A*A+B*B
    U,V,rows,cols=[],[],[],[]
    for i,j in frames:
        p,q=(i,j),(-j,i)
        h=i*i+j*j
        x,y=A*A*i*i+B*B*j*j,A*A*j*j+B*B*i*i
        for sign in (1,-1):
            rows.append((p,q,h,x,y,sign))
            U.append((np.sqrt(x)*np.array(p)+sign*np.sqrt(y)*np.array(q))/(h*np.sqrt(g)))
        for v,z in ((p,x),(q,y)):
            cols.append((v,z))
            V.append(np.array([A*v[0],B*v[1]])/np.sqrt(z))
    cb=[]
    for p,q,h,x,y,sg in rows:
        for v,z in cols:
            lo=hi=0
            for w,s,rad in ((p,1,x),(q,sg,y)):
                coef=s*(A*A*w[0]*v[0]+B*B*w[1]*v[1])
                n=math.isqrt(H*H*rad//z)
                a,b=coef*n,coef*(n+int(n*n*z!=H*H*rad))
                lo+=min(a,b)
                hi+=max(a,b)
            cb.append((F(lo,H*h*g),F(hi,H*h*g)))
    return np.array(U),np.array(V),np.array([float((l+h)/2) for l,h in cb]),cb

def thresholds(rows):
    a=np.arctan2(rows[:,1],rows[:,0])
    cuts=np.sort((a+np.pi/2)%np.pi)
    mid=(cuts+np.r_[cuts[1:],cuts[0]+np.pi])/2
    ss=np.where(np.cos(mid[:,None]-a)>0,1,-1)
    return {tuple(s*s[-1]) for s in ss}

def price(D,S,eq):
    f=S@D
    return np.where(eq,S[:,::2]*f[:,::2]+abs(f[:,1::2]),
                       S[:,::2]*f[:,1::2]+abs(f[:,::2])).sum(axis=1)

def dotlb(J,cb):
    return sum(int(a)*(lo if a>=0 else hi) for a,(lo,hi) in zip(J.ravel(),cb) if a)

def run(A,B,fs,label):
    k=len(fs)
    N=2*k
    U,V,C,cb=instance(A,B,fs)
    Q=np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep=np.ones(N*N,bool)
    keep[(np.arange(k)*2+1)*(N+1)]=False
    c=(C-Q/2)[keep]
    S=(1-2*((np.arange(1<<(N-1))[:,None]>>np.arange(N))&1))
    Sf=S.astype(float)
    eq=S[:,::2]==S[:,1::2]
    groups=[thresholds(U),thresholds(V)]
    Ubound=None
    for it in range(25):
        if time.monotonic()-start>267:
            print("time cutoff",label,A,B,it,flush=True)
            return
        keys=[(side,s) for side,ss in enumerate(groups) for s in sorted(ss)]
        G=len(keys)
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
                  method='highs-ds',options={'time_limit':18.,
                  'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not r.success:
            print("LP stopped",label,A,B,it,r.message,flush=True)
            return
        w=r.x[1:].reshape(G,k+1)
        m=np.floor(np.maximum(w[:,0],0)*H).astype(np.int64)
        if sum(m)>H:
            m[m.argmax()]-=sum(m)-H
        t=np.clip(np.rint(w[:,1:]*H).astype(np.int64),-m[:,None],m[:,None])
        z=2*(np.column_stack([m,t]).ravel()@P.reshape(G*(k+1),-1).astype(np.int64))-int(sum(m))*Q
        ell=F(round(H*r.x[0]),H)
        err=max(abs(ell*(b-F(int(q),2))-F(int(zz),2*H))
                for zz,q,bb in zip(z,Q,cb) for b in bb)
        L=math.floor(R*(ell/(1+2*N*N*err)-1))
        D=np.zeros(N*N)
        D[keep]=r.eqlin.marginals
        D=D.reshape(N,N)
        val=price(D,Sf,eq)
        # Exact dual upper bounds on the full-face radial margin.
        for den in (16,1024,1<<20):
            J=np.rint(D/max(abs(D.ravel()))*den).astype(np.int64)
            gamma=int(price(J,S,eq).max())
            center=F(int(J.ravel()@Q),2)
            signal=dotlb(J,cb)-center
            if signal<=0:
                continue
            ub=math.ceil(R*((gamma-center)/signal-1))
            Ubound=ub if Ubound is None else min(Ubound,ub)
            if signal+center>gamma:
                print("EXACT SEPARATOR",label,A,B,fs,"gamma",gamma,
                      "gap >=",signal+center-gamma,"D",J.tolist(),flush=True)
                return
        if it==0 and r.x[0]<0.99999:
            # Rigorous deficit when every atom has a threshold party.
            best=0
            for den in (16,256,1<<16):
                J=np.rint(D/max(abs(D.ravel()))*den).astype(np.int64)
                caps=[]
                for side in (0,1):
                    ss=np.array(sorted(groups[side]),np.int64)
                    caps.append(int(price(J.T if side else J,ss,ss[:,::2]==ss[:,1::2]).max()))
                cap=max(caps)
                full=int(price(J,S,eq).max())
                if full>cap:
                    best=max(best,math.floor((1<<24)*(dotlb(J,cb)-cap)/(full-cap)))
            print("necessary mass with neither party a planar threshold >=",best,"/16777216",label,A,B,flush=True)
        if L>0:
            print("EXACT LOCAL",label,(A,B),"k",k,"radial excess in units 2^-36",
                  [L,Ubound],"round",it,"used groups",np.count_nonzero(m),flush=True)
            return
        old=G
        for side,ratings in enumerate((val,price(D.T,Sf,eq))):
            cap=-r.ineqlin.marginals[0]+np.dot(D.ravel(),Q/2)
            count=0
            for i in np.argsort(-ratings,kind='stable'):
                if ratings[i]<cap+5e-12:
                    break
                ss=tuple(S[i])
                if ss not in groups[side]:
                    groups[side].add(ss)
                    count+=1
                    if count==k+4:
                        break
        if sum(map(len,groups))==old:
            break
    print("UNRESOLVED",label,(A,B),"radial excess bounds /2^36",[L,Ubound],"round",it,flush=True)

fs1=[(40,9),(5,12),(15,8),(9,40),(21,20),(24,7)]
run(16,1,fs1,"previously unresolved")
for A,B in [(3,1),(8,1),(16,1),(2,1),(32,1),(8,7)]:
    if time.monotonic()-start>267:
        break
    # Frames at O(b/a), at fixed nonaxial angles, and the two axes of reflection.
    fs=[(1,0),(4*A,B),(A,B),(2*A,3*B),(3,2),(1,1),(2,3)]
    run(A,B,fs,"two-scale")
```
