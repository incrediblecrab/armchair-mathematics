```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time, math, importlib.util
from itertools import combinations
from fractions import Fraction
import numpy as np
from scipy.linalg import solve

# A single projector certificate for a whole family of optional deletions.
# For the actual E, T=D^(1/2) 1_{B>0} D^(1/2), 0<=T<=D=diag(x).
# At a violating maximizer (ETE)_ii=F and (TE)_ii>3*x_i/4.
# Let U=[I;E]T[I;E]' and V=[I;E](D-T)[I;E]'. Both are PSD,
# and U+V=sum_j x_j b_j b_j' with b_j=[unit_j; actual neighbors of j].
# Relax only the consistency between different columns' neighborhood choices.
# If Z>=0 and Z-M>=0 where M encodes sum y_i(ETE)_ii+sum z_i(TE)_ii,
# then F sum(y) <= sum_j x_j (b_j'Z b_j -3z_j/4), for z>=0.
# Nonnegative multiples of actual-degree tangent constraints can be added.
# This uses strict row stationarity even at an arbitrarily light bag.
hs="""
357bf3bfafd7f8 3dfe76dedf5ff0 777b1fbfb7d3f0 3eb5dfbf9fe3f0
3779d79fdfebf8 3797dfa7bfdbf4 3ed3dfbfafd3f0 3fdb5ebfafd3f0
5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0
66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8
767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 77b7addedf1ff0
7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0
7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8
7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0
3cfabfcfefebb8 3cfe9f9fdfdbf0 3fbd5ebf9fe3f0 5a7befd7dfdbf0
5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c
5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0
7763dfbfb7e3f0
""".split()
n=11; full=2047; I=np.eye(n,dtype=np.int64)
masks=np.arange(2048,dtype=np.int64)
bits=((masks[:,None]>>np.arange(n))&1).astype(np.int64)
pairs=list(combinations(range(n),2))
def data(h):
    E=np.zeros((n,n),np.int64)
    for k,(i,j) in enumerate(pairs):E[i,j]=E[j,i]=(int(h,16)>>k)&1
    a=E@(1<<np.arange(n)); w=[0]*2048
    for s in range(1,2048):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&int(a[b.bit_length()-1])])
    w=np.array(w); assert w[-1]==4
    choices=[]
    for j in range(n):
        S=masks[(masks&a[j])==masks]
        other=full^(1<<j)
        for p,q in ((1,3),(2,2),(3,1)):
            # Every such S must obstruct every possible budget partition
            # even if all other joins stay present.
            L=masks[((masks&other)==masks)&(w<=p)&(w[masks^other]<=q)]
            if len(L):
                S=S[np.all(w[S[:,None]&L[None,:]]>=p,axis=1)]
        assert int(a[j]) in S
        choices.append(S)
    return E,choices

def pd(M):
    b=[[int(z) for z in row] for row in M];last=1
    for i in range(len(b)):
        p=b[i][i]
        if p<=0:return False
        for j in range(i+1,len(b)):
            for k in range(j,len(b)):
                b[j][k]=(p*b[j][k]-b[i][j]*b[i][k])//last
        last=p
    return True

def task(E,C,deadline,verbose=False):
    a=E@(1<<np.arange(n))
    if any(len(s)==0 for s in C):return True,("structural",)
    own=np.repeat(np.arange(n),list(map(len,C)))
    r=bits[np.concatenate(C)]
    # Center coordinates at the parent to keep a saturated-only certificate
    # eleven-dimensional. Optional deletions yield extra coordinates.
    dif=(r-E[:,own].T)
    take=np.flatnonzero(np.any(dif!=0,axis=0))
    atoms=np.c_[I[own],dif[:,take]]
    m=atoms.shape[1]; ix,jx=np.triu_indices(m); f=1+(ix!=jx).astype(int); d=len(f)
    # e_j'=atom' L', E_:j'=atom' N'.
    L=np.c_[I,np.zeros((n,len(take)),np.int64)]
    N=np.c_[E,I[:,take]]
    YY=N[:,:,None]*N[:,None,:]
    ZZ=L[:,:,None]*N[:,None,:]+N[:,:,None]*L[:,None,:]
    # The coefficient of ZZ is z_i/2.
    tau=[1-4*I[own]]
    for aa,b in ((0,1),(1,8),(1,4)):
        tau.append(16*(b-aa)**2*r-9*b*b*I[own]-9*b*(b-2*aa))
    P=np.column_stack(tau); scale=np.array([1<<(int(u)-1).bit_length() for u in np.max(abs(P),axis=0)])
    p=P/scale
    # y_n=1-sum_{i<n}y_i. Variables: upper half Z, y_0..y_9,
    # nonnegative z_0..z_10, tangent multipliers, scalar upper bound.
    B=np.c_[-(YY[:-1]-YY[-1])[:,ix,jx].T,-.5*ZZ[:,ix,jx].T]
    c0=YY[-1,ix,jx]
    end=d+B.shape[1]; z0=d+n-1; t0=end
    vlen=end+p.shape[1]+1
    G=np.zeros((len(own),vlen))
    G[:,:d]=-atoms[:,ix]*atoms[:,jx]*f
    G[np.arange(len(own)),z0+own]=.75
    G[:,t0:-1]=-p;G[:,-1]=1.
    def unpack(v):
        Z=np.empty((m,m));Z[ix,jx]=Z[jx,ix]=v
        return Z
    def cert(v):
        K=1<<27
        if np.max(abs(v[:-1]))*K>2**49:return None
        y=np.rint(v[d:z0]*K).astype(np.int64);y=np.r_[y,K-int(y.sum())]
        z=np.maximum(0,np.rint(v[z0:end]*K)).astype(np.int64)
        la=np.maximum(0,np.rint(v[end:-1]*K/scale)).astype(np.int64)
        H=unpack(np.rint(v[:d]*K)).astype(np.int64)
        H2=2*H-2*np.einsum("i,ijk->jk",y,YY)-np.einsum("i,ijk->jk",z,ZZ)
        # Exact positive definiteness of both matrices, allowing a small
        # diagonal repair before taking the exact columnwise upper bound.
        bump=0
        for j in range(22):
            if pd(H+bump*np.eye(m,dtype=np.int64)) and pd(H2+2*bump*np.eye(m,dtype=np.int64)):break
            bump=max(1,2*bump)
        else:return None
        H=H+bump*np.eye(m,dtype=np.int64)
        cc=16*(np.sum((atoms@H)*atoms,axis=1)+P@la)-12*z[own]-9*K
        if max(cc)<0:
            return (int(max(cc)),16*K,len(own),m,bump)
        return None

    # Use Clarabel's SDP cone when installed, otherwise a small dense
    # log-det barrier with analytic Hessian. Neither solver is trusted.
    if importlib.util.find_spec("clarabel"):
        import clarabel
        from scipy import sparse
        # Clarabel uses upper triangular column-major svec.
        order=np.lexsort((ix,jx))
        svec=np.sqrt(f[order])
        b1=np.zeros((d,vlen));b1[np.arange(d),order]=-svec
        b2=b1.copy();b2[:,d:end]=-B[order]*svec[:,None]
        zr=np.arange(z0,vlen-1)
        H=np.vstack((-G,-np.eye(vlen)[zr],b1,b2))
        rhs=np.r_[np.zeros(len(G)+len(zr)),np.zeros(d),-c0[order]*svec]
        cones=[clarabel.NonnegativeConeT(len(G)+len(zr)),clarabel.PSDTriangleConeT(m),clarabel.PSDTriangleConeT(m)]
        st=clarabel.DefaultSettings();st.verbose=False;st.max_iter=80
        st.time_limit=max(.3,deadline-time.monotonic())
        sol=clarabel.DefaultSolver(sparse.csc_matrix((vlen,vlen)),np.eye(1,vlen,vlen-1).ravel(),
                 sparse.csc_matrix(H),rhs,cones,st).solve()
        v=np.array(sol.x)
        cc=cert(v) if np.isfinite(v).all() and v[-1]<.56251 else None
        return cc is not None,cc or ("open",str(sol.status),round(float(v[-1]),7),len(own))
    v=np.zeros(vlen);v[:d]=(5*np.eye(m))[ix,jx];v[d:z0]=1/n
    v[z0:end]=.05;v[end:-1]=.02;v[-1]=max(1.,1-min(G@v))
    def eval0(v,need):
        slack=G@v;t=v[z0:-1]
        if min(slack)<=0 or min(t)<=0:return None
        h0=unpack(v[:d]);h1=unpack(v[:d]+B@v[d:end]-c0)
        chol=[]
        for h in (h0,h1):
            try:chol.append(np.linalg.cholesky(h))
            except np.linalg.LinAlgError:return None
        obj=v[-1]-mu*(np.log(slack).sum()+np.log(t).sum()+sum(2*np.log(np.diag(c)).sum() for c in chol))
        if not need:return obj
        gx=G/slack[:,None]
        g=-gx.sum(0);g[z0:-1]-=1/t
        H=gx.T@gx;zr=np.arange(z0,vlen-1);H[zr,zr]+=1/t**2
        for h,k in ((h0,0),(h1,1)):
            inv=np.linalg.inv(h)
            grad=-inv[ix,jx]*f
            hh=(inv[ix[:,None],ix]*inv[jx[:,None],jx]+inv[ix[:,None],jx]*inv[jx[:,None],ix])*(f[:,None]*f)/2
            g[:d]+=grad;H[:d,:d]+=hh
            if k:
                g[d:end]+=B.T@grad
                tmp=hh@B;H[:d,d:end]+=tmp;H[d:end,:d]+=tmp.T;H[d:end,d:end]+=B.T@tmp
        g*=mu;g[-1]+=1
        return obj,g,mu*H
    for mu in (.08,.012,.002,.0003,.000045,.000007,.000001,1.5e-7,2e-8):
        for it in range(35):
            if time.monotonic()>deadline:return False,("time",round(v[-1],7),len(own))
            cur,g,H=eval0(v,True)
            if v[-1]<.562495:
                cc=cert(v)
                if cc:return True,cc
            ds=np.sqrt(np.maximum(H.diagonal(),1e-20))
            R=H/ds[:,None]/ds
            step=-solve(R+np.eye(vlen)*1e-12,g/ds,assume_a="pos")/ds
            change=float(g@step)
            if -change<.05*mu:break
            step0=1.
            for j in range(48):
                w=v+step0*step
                val=eval0(w,False)
                if val is not None and val<=cur+.02*step0*change:
                    v=w;break
                step0*=.5
            else:break
    cc=cert(v)
    return cc is not None,cc or ("open",round(float(v[-1]),7),len(own))

start=time.monotonic()
print("SDP backend", "clarabel" if importlib.util.find_spec("clarabel") else "numpy/scipy logdet",flush=True)
closed=[];fixed=[];opens=[]
for h in hs:
    if time.monotonic()-start>185:break
    E,C=data(h)
    ok,info=task(E,C,min(start+191,time.monotonic()+9))
    print("robust",h,ok,info,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ok:closed.append(h)
    else:
        opens.append(h)
        if len(opens)<=8:
            ok,info=task(E,[np.array([a]) for a in E@(1<<np.arange(n))],min(start+198,time.monotonic()+5))
            print("fixed only",h,ok,info,flush=True)
            if ok:fixed.append(h)

# Explicitly branch one adjacency bit. Every retained column still contains
# all choices actually possible on its branch; if no choices remain, the
# branch has a budget partition. No monotonicity assumption on s+.
for h in opens[:3]:
    if time.monotonic()-start>237:break
    E,C=data(h);stack=[C];done=0;count=0
    while stack and count<18 and time.monotonic()-start<253:
        c=stack.pop();count+=1
        ok,info=task(E,c,min(start+259,time.monotonic()+7))
        if ok:done+=1;continue
        cand=[]
        for i,j in pairs:
            s=np.mean((c[i]>>j)&1);t=np.mean((c[j]>>i)&1)
            if 0<s<1 and 0<t<1:
                cand.append(((len(c[i])+len(c[j]))*(s*(1-s)+t*(1-t)),i,j))
        if not cand:
            stack.append(c);break
        _,i,j=max(cand)
        for e in (0,1):
            cc=c.copy()
            cc[i]=c[i][((c[i]>>j)&1)==e];cc[j]=c[j][((c[j]>>i)&1)==e]
            stack.append(cc)
    if not stack:closed.append(h)
    print("edge tree",h,"nodes",count,"exact leaves",done,"pending",len(stack),flush=True)
print("new robust closures",closed,"fixed-only passes",fixed,"cumulative robust",34+len(closed),"/83")
```
