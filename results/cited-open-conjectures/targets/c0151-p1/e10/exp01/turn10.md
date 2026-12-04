```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix

# For a row multiplier d_i>0 and any PSD C, stationarity gives
# p sum_i d_i w_i <= sum_ij U_ij (d_i A_ij+C_ij)^2/d_i.
# Indeed the weighted inner product of H_ij=(S_+)_ij/sqrt(w_i w_j)
# with d_i A_ij+C_ij is >= p sum d_i w_i, and the weighted square
# norm of H with row weights d_i is p sum d_i w_i. Rewiring permits
# adding b_i(A_ij-sigma_i 1_{j in T_i}) to the numerator, b_i>=0.
# Test these certificates in batches on spanning subgraphs. Keep p>4/9
# STRICT: an exact dual optimum of zero can suffice, even on a boundary.
ids = [4346439257856,4385001876236,4385010472608,28546486977968,
       35132764323840,30634833351840,34200469184608,24993994715296,
       2184904627632,10956301846840,29626583478016,17041120524384]
pairs=list(itertools.combinations_with_replacement(range(10),2))
def run(gid,fixed=False,control=False,limit=24):
    start=time.monotonic()
    C=np.zeros((10,10),dtype=int)
    for j in range(10):
        for i in range(j):C[i,j]=C[j,i]=(gid>>(j*(j-1)//2+i))&1
    edges=[(i,j) for i,j in pairs if C[i,j]]
    nbs=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in C]
    I,F={0},{0}
    for t in range(1,1024):
        b=t&-t;i=b.bit_length()-1;s=t^b
        if s in I and not s&nbs[i]:I.add(t)
        if s in F and (s&nbs[i]) in I:F.add(t)
    bits=np.array([[(t>>i)&1 for i in range(10)] for t in range(1024)],dtype=int)
    legal=[bits[[t for t in sorted(F) if not t&1<<i]] for i in range(10)]
    two={a|b for a in I for b in I}
    three={a|b for a in two for b in I}
    assert any((1023^t) in three for t in I)
    ne=len(edges);sz=55+ne;eye=np.eye(sz,dtype=np.int64)
    U=np.zeros((10,10,sz),dtype=np.int64);M=np.zeros_like(U)
    for k,(i,j) in enumerate(pairs):U[i,j]=U[j,i]=eye[k]
    for k,(i,j) in enumerate(edges):M[i,j]=M[j,i]=eye[55+k]
    w=U.sum(axis=1);D=M.sum(axis=1);full=D.sum(axis=0)
    if control:
        u=np.outer([3]*4+[4]*6,[3]*4+[4]*6)
        x0=np.r_[[u[i,j] for i,j in pairs],[u[i,j] for i,j in edges]]
    rows=[];rhs=[];strict=[];names=[];seen=set()
    def add(a,b=0,s=False,name="base"):
        a=np.array(a,dtype=np.int64)
        if control:assert int(a@x0)<=int(b)*1296,(name,int(a@x0),int(b)*1296)
        g=math.gcd(int(np.gcd.reduce(abs(a))),abs(int(b))) or 1
        a//=g;b=int(b)//g;key=(a.tobytes(),b,bool(s))
        if key not in seen:
            seen.add(key);rows.append(a);rhs.append(b);strict.append(int(s));names.append(name)
    add(w.sum(axis=0),1);add(-w.sum(axis=0),-1)
    add(3*full,2);add(-27*full,-16,True)
    for i,j in edges:
        add(M[i,j]-U[i,j])
        if fixed:add(U[i,j]-M[i,j])
    for i in range(10):
        add(4*(w.sum(axis=0)+w[i])-9*(C[i]@w),s=True)
        add(4*(w[i]+U[i,i])-9*D[i],s=True)
        for j in range(10):
            for k in (0,3,6):
                add(4*((256-32*k)*w[j]+256*U[i,j])-9*(16-k)**2*(C[i]@U[:,j]),s=True)
    for t in range(1,1024):
        z=bits[t];sub=np.einsum("i,ijk,j->k",z,M,z,optimize=True)
        if t in three:
            chrom=1 if t in I else 2 if t in two else 3
            if all((t|(1<<i)) not in (I if chrom==1 else two if chrom==2 else three)
                   for i in range(10) if not (t>>i)&1):
                add(9*sub-9*chrom*full,-4*chrom,True,"interlace")
    def psdu(z):add(-np.einsum("i,ijk,j->k",z,U,z,optimize=True),name="moment")
    def ms(z):add(np.einsum("i,ijk,j->k",z,3*M-2*U,z,optimize=True),name="Turan")
    for t in [1023]+[1023^(1<<i) for i in range(10)]:ms(bits[t])
    def packmat(B,X):return np.einsum("ij,ijk->k",B,X,optimize=True)
    # Store every witness using a common denominator for shifts and dyadic
    # row multipliers, so lcm(d_i) cannot overflow even with ten rows.
    def witness(Z,h,b,T,sgn):
        L=16;Z=np.rint(L*Z).astype(np.int64)
        a=np.array([2**int(np.clip(round(math.log2(max(float(v),1/16)))+4,0,8))
                    for v in h],dtype=np.int64)
        # d=a/16, b=b0/16, C=ZZ^T/L^2. Numerators below scaled by 256.
        b0=np.clip(np.rint(16*b),0,256).astype(np.int64)
        shift=Z@Z.T-16*(b0*sgn)[:,None]*T
        edge=(16*(a+b0))[:,None]
        fac=256//a
        # Square numerator and divide by a/16. Multiply by 9*256^2*16.
        # Equivalently multiply original inequality by 9*256*16*256:
        # 9 sum (256/a_i) num^2 >= 4*256^2 sum a_i w_i.
        add(4*65536*(a@w)-9*(packmat(fac[:,None]*shift**2,U)+
            packmat(fac[:,None]*edge*(2*shift+edge),M)),s=True,name="rowGram")
    def root(G,w0):
        s=np.sqrt(np.maximum(w0,.0001));e,v=np.linalg.eigh(s[:,None]*G*s)
        return (v*np.sqrt(np.maximum(-e,0)))/s[:,None]
    empty=np.zeros((10,10),dtype=int);ones=np.ones(10);zero=np.zeros(10)
    witness(root(C,ones),ones,zero,empty,ones.astype(int))
    if control:
        # Nontrivial row multipliers and both rewiring signs.
        rng=np.random.default_rng(42)
        for _ in range(120):
            T=np.array([L[rng.integers(len(L))] for L in legal])
            witness(rng.normal(size=(10,4)),2.**rng.integers(-3,4,10),
                    rng.uniform(0,3,10),T,rng.choice([-1,1],10))
        print("exact equality control",len(rows),"rows",flush=True);return
    for step in range(45):
        H=np.array(rows);B=np.array(rhs,dtype=np.int64);ss=np.array(strict)
        scale=np.maximum(1,np.maximum(np.abs(H).max(axis=1),abs(B)))
        # Every marked inequality is strict at a positive-weight crossing.
        # Bound the maximum common slack. Numerical optimization is discovery only.
        mat=np.column_stack([H/scale[:,None],ss])
        r=linprog(np.r_[np.zeros(sz),-1.],A_ub=csr_matrix(mat),b_ub=B/scale,
                  bounds=[(0,1)]*sz+[(-1,1)],method="highs")
        if not r.success:
            print(gid,"solver",r.status,flush=True);return
        if -r.fun<=1e-8:
            nz=np.flatnonzero(-r.ineqlin.marginals>1e-12)
            for L in (10**15,10**18):
                ys=[max(0,round(-float(r.ineqlin.marginals[j])*L/int(scale[j]))) for j in nz]
                res=[0]*sz;num=0;ssum=0
                for j,u in zip(nz,ys):
                    num+=u*int(B[j]);ssum+=u*int(ss[j])
                    for k in np.flatnonzero(H[j]):res[k]-=u*int(H[j,k])
                num+=sum(max(0,v) for v in res)
                if num<0 or (num==0 and ssum>0):
                    print(gid,"fixed" if fixed else "optional","CERT",Fraction(num,L),
                          "strict multiplier",ssum,"round",step,"types",
                          {n:sum(u>0 and names[j]==n for j,u in zip(nz,ys)) for n in set(names)},
                          flush=True);return
        x=r.x[:-1];uu=U@x;mm=M@x;ww=w@x
        vals,vs=np.linalg.eigh(uu)
        for v in vs[:,vals< -1e-8].T:psdu(np.rint(32*v/max(abs(v))).astype(int))
        B0=3*mm-2*uu
        for v in [ones]+[np.eye(10)[i]+.05 for i in range(10)]:
            z=minimize(lambda v:(-v@B0@v,-2*B0@v),v,jac=True,
                       bounds=[(0,1)]*10,method="L-BFGS-B").x
            if z@B0@z>1e-8:ms(np.rint(32*z).astype(int))
        G=np.clip(mm/np.maximum(uu,1e-8),0,1)
        Z=root(G,ww)+.002*np.eye(10)
        h=ones.copy();b=zero.copy();T=empty.copy();sgn=np.ones(10,dtype=int)
        for alt in range(2):
            def obj(x):
                Z=x[:100].reshape(10,10);h=x[100:110];b=x[110:]
                V=Z@Z.T-(b*sgn)[:,None]*T
                A=(h+b)[:,None];inv=1/h[:,None]
                Y=(uu*V+mm*A)*inv
                tail=(uu*V*V+mm*A*(2*V+A))*inv
                g1=(2*(Y+Y.T)@Z).ravel()
                g2=2*np.sum(mm*(V+A)*inv,axis=1)-tail.sum(axis=1)/h-4*ww/9
                g3=2*np.sum(mm*(V+A)*inv-Y*(sgn[:,None]*T),axis=1)
                return tail.sum()-4*ww@h/9,np.r_[g1,g2,g3]
            y=minimize(obj,np.r_[Z.ravel(),h,b],jac=True,method="L-BFGS-B",
                       bounds=[(-3,3)]*100+[(1/16,8)]*10+[(0,8)]*10,
                       options={"maxiter":120,"ftol":1e-12}).x
            Z=y[:100].reshape(10,10);h=y[100:110];b=y[110:]
            witness(Z,h,b,T,sgn)
            if alt==0:
                Y=(uu*(Z@Z.T)+mm*h[:,None])/h[:,None]
                for i,S in enumerate(legal):
                    val=S@Y[i];k=np.argmax(abs(val));T[i]=S[k]
                    sgn[i]=1 if val[k]>=0 else -1
        if time.monotonic()-start>limit:break
    print(gid,"fixed" if fixed else "optional","open",step,"rows",len(rows),
          "relaxed seed",np.rint(1000*ww).astype(int).tolist(),flush=True)
part=np.array([0]*4+[1]*3+[2]*3)
ctl=sum(int(part[i]!=part[j])<<(j*(j-1)//2+i) for j in range(10) for i in range(j))
run(ctl,control=True)
start=time.monotonic()
for k,gid in enumerate(ids):
    left=255-(time.monotonic()-start)
    if left<5:break
    run(gid,5<=k<=7,limit=min(21,left-3))
```
