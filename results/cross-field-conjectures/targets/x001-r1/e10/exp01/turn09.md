```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import math, time
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Include the transpose of every planted block. This makes Alice's and
# Bob's setting lists identical after reordering. The added frames move
# with b/a and therefore escape the fixed-frame near-rank-one certificates.
start = time.monotonic()
H = 1 << 48
R = 1 << 36

def box(n,d):
    t = math.isqrt(H*H*n//d)
    return F(t,H),F(t+int(t*t*d != H*H*n),H)
def mul(x,y):
    a = [p*q for p in x for q in y]
    return min(a),max(a)
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def times(c,x):
    return min(c*x[0],c*x[1]),max(c*x[0],c*x[1])

def settings(A,B,fs):
    g=A*A+B*B
    U,V=[],[]
    for i,j in fs:
        h=i*i+j*j
        p,q=(i,j),(-j,i)
        x,y=A*A*i*i+B*B*j*j,A*A*j*j+B*B*i*i
        c,d=box(x,g),box(y,g)
        for e in (1,-1):
            U.append([add(times(F(p[l],h),c),times(F(e*q[l],h),d)) for l in range(2)])
        for v,z in ((p,x),(q,y)):
            V.append([times(t*w,box(1,z)) for t,w in zip((A,B),v)])
    W=[box(A*A,g),box(B*B,g)]
    G=U+V
    lo,hi=[],[]
    for u in G:
        for v in G:
            l,r=add(*[mul(w,mul(p,q)) for w,p,q in zip(W,u,v)])
            lo.append(math.floor(H*l)); hi.append(math.ceil(H*r))
    return np.array(lo,np.int64),np.array(hi,np.int64),np.array(
        [[float((a+b)/2) for a,b in u] for u in G])

def signs(idx,n):
    return (1-2*((idx[:,None]>>np.arange(n))&1)).astype(np.int8)

def threshold_pool(G):
    a=np.arctan2(G[:,1],G[:,0])
    cuts=np.sort((a+np.pi/2)%np.pi)
    mid=(cuts+np.r_[cuts[1:],cuts[0]+np.pi])/2
    ss=np.where(np.cos(mid[:,None]-a)>0,1,-1).astype(np.int8)
    return {tuple(s*s[-1]) for s in ss}

def scores(D,S):
    f=S@D
    eq=S[:,::2]==S[:,1::2]
    return np.where(eq,S[:,::2]*f[:,::2]+abs(f[:,1::2]),
                       S[:,::2]*f[:,1::2]+abs(f[:,::2])).sum(axis=1)

def run(A,B,fs):
    k=2*len(fs)
    n=2*k
    half=n//2
    perm=np.r_[half:n,0:half]
    Q=np.kron(np.eye(k,dtype=np.int64),[[1,1],[1,-1]])[:,perm]
    assert np.array_equal(Q,Q.T)
    lo,hi,G=settings(A,B,fs)
    c=(lo+hi)/(2*H)-Q.ravel()/2
    keep=np.triu(np.ones((n,n),bool))
    ix=2*np.arange(k//2)+1
    keep[ix,ix+half]=False
    keep=keep.ravel()
    groups=threshold_pool(G)
    bestupper=None
    for it in range(24):
        if time.monotonic()-start>263:
            print("time cutoff",k,A,B,it,flush=True)
            return
        keys=sorted(groups)
        ng=len(keys)
        # 2P = Z+Z^T, with all coordinates in common physical order.
        P=np.zeros((ng,k+1,n,n),np.int8)
        for h,ss in enumerate(keys):
            s=np.array(ss,np.int8)
            eq=s[::2]==s[1::2]
            fixed=perm[2*np.arange(k)+(~eq)]
            free=perm[2*np.arange(k)+eq]
            P[h,0][:,fixed]=np.outer(s,s[::2])
            for j,f in enumerate(free):
                P[h,j+1,:,f]=s
        P=P+P.transpose(0,1,3,2)
        X=P.reshape(ng,k+1,-1)[:,:,keep].astype(float)/2
        X[:,0,:]-=Q.ravel()[keep]/2
        E=sparse.csc_matrix(np.column_stack([-c[keep],X.reshape(ng*(k+1),-1).T]))
        block=np.zeros((2*k,k+1))
        block[:,0]=-1
        block[:k,1:]=np.eye(k)
        block[k:,1:]=-np.eye(k)
        mass=np.zeros(1+ng*(k+1))
        mass[1::k+1]=1
        T=sparse.vstack([mass[None,:],sparse.hstack([
            sparse.csc_matrix((2*k*ng,1)),sparse.kron(sparse.eye(ng),block)])],format="csc")
        r=linprog(np.r_[-1.,np.zeros(ng*(k+1))],A_eq=E,b_eq=np.zeros(keep.sum()),
                  A_ub=T,b_ub=np.r_[1.,np.zeros(2*k*ng)],
                  bounds=[(0,None)]+([(0,None)]+[(None,None)]*k)*ng,
                  method="highs-ds",options={"time_limit":16.,
                  "primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
        if not r.success:
            print("LP stopped",k,A,B,it,r.message,flush=True)
            return
        w=r.x[1:].reshape(ng,k+1)
        m=np.floor(np.maximum(0,w[:,0])*H).astype(np.int64)
        if int(m.sum())>H:
            m[m.argmax()]-=int(m.sum())-H
        t=np.clip(np.rint(w[:,1:]*H).astype(np.int64),-m[:,None],m[:,None])
        zz=np.column_stack([m,t]).ravel()@P.reshape(ng*(k+1),-1).astype(np.int64)-int(m.sum())*Q.ravel()
        e=round(r.x[0]*H)
        err=max(abs(e*(2*int(b)-H*int(q))-H*int(z))
                for l,h,q,z in zip(lo,hi,Q.ravel(),zz) for b in (l,h))
        lb=F(e*H,H*H+n*n*err)
        if lb>=1:
            print("EXACT TRANSPOSE-CLOSED LOCAL","k",k,"A,B",A,B,"original frames",fs,
                  "radial excess *2^36 >=",math.floor((lb-1)*R),
                  "groups",np.count_nonzero(m),"round",it,flush=True)
            return
        D=np.zeros(n*n)
        D[keep]=r.eqlin.marginals
        D=D.reshape(n,n)
        D=(D+D.T)/2
        if not abs(D).max():
            print("zero pricing direction",k,A,B,it,flush=True)
            return
        cap=-r.ineqlin.marginals[0]+(D*Q).sum()/2
        candidates=[]
        top=-np.inf
        for offset in range(0,1<<(n-1),8192):
            ix=np.arange(offset,min(offset+8192,1<<(n-1)))
            S=signs(ix,n)
            vv=scores(D[:,perm],S)
            top=max(top,vv.max())
            ix1=np.argsort(-vv,kind="stable")[:3*n]
            candidates.extend((float(vv[j]),int(ix[j])) for j in ix1 if vv[j]>cap+3e-12)
        if D.ravel()@((lo+hi)/(2*H))>top+1e-11:
            for den in (16,256,1<<16,1<<24):
                J=np.rint(D/abs(D).max()*den).astype(np.int64)
                gamma=max(int(scores(J[:,perm],signs(np.arange(
                    off,min(off+8192,1<<(n-1))),n)).max())
                    for off in range(0,1<<(n-1),8192))
                sig=F(sum(int(a)*int(l if a>=0 else h) for a,l,h in zip(J.ravel(),lo,hi)),H)
                if sig>gamma:
                    K=max(0,(int(abs(J).sum())-gamma)//4)+1
                    M=J+K*Q
                    beta=max(int(np.abs(signs(np.arange(off,min(off+8192,1<<(n-1))),n)@M).sum(axis=1).max())
                             for off in range(0,1<<(n-1),8192))
                    assert beta==gamma+2*k*K
                    print("EXACT SEPARATOR",k,A,B,fs,"gamma",gamma,"K",K,"beta",beta,
                          "projected gap >=",sig-gamma,"M common order",M.tolist(),flush=True)
                    raise SystemExit
        old=len(groups)
        for _,i in sorted(candidates,key=lambda v:(-v[0],v[1])):
            groups.add(tuple(signs(np.array([i]),n)[0]))
            if len(groups)>=old+n:
                break
        if len(groups)==old:
            print("unresolved",k,A,B,fs,"radial excess lower *2^36",math.floor((lb-1)*R),
                  "round",it,flush=True)
            return

base=[(1,0),(12,5),(5,12),(21,20),(35,12)]
for A,B,fs in [
    (4,3,base[:3]),(8,1,base[:3]),(4,3,base[:4]),(8,7,base[:4]),
    (16,1,[(16,1),(3,2),(4,3),(1,3)]),(8,1,base[:5]),
    (4,3,base[:5]),(3,1,[(1,0),(12,1),(3,1),(3,2),(1,3)]),
    (32,1,base[:4]),(17,12,base[:4])]:
    if time.monotonic()-start>263:
        break
    run(A,B,fs)
```
