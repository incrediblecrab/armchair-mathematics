```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, time, hashlib
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix, hstack
from fractions import Fraction

# Keep stationarity BEFORE multiplying its row by w_i. This also constrains
# cells whose weights tend to zero. For x_i=sqrt(W) a_i and P=P_+,
# F_ij=(AQ)_ij, B_ij=A_ij w_j, and Q=sqrt(W) P sqrt(W), the two
# arrow matrices below are Gram matrices for P and I-P, respectively.
# The shared Gram-gap cut uses ||P C_w||_F^2 <= ||S+C_w||_F^2-p,
# where C_w=sqrt(W) C sqrt(W), C>=0. All discovery cuts are integer.
pairs=list(itertools.combinations_with_replacement(range(10),2))
def test(gid,fixed=False,control=False,seconds=65):
    start=time.monotonic()
    A=np.zeros((10,10),dtype=int)
    for j in range(10):
        for i in range(j): A[i,j]=A[j,i]=(gid>>(j*(j-1)//2+i))&1
    edges=[(i,j) for i,j in pairs if A[i,j]]
    nbs=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in A]
    ind,tf={0},{0}
    for t in range(1,1024):
        b=t&-t;i=b.bit_length()-1;s=t^b
        if s in ind and not s&nbs[i]:ind.add(t)
        if s in tf and (s&nbs[i]) in ind:tf.add(t)
    two={x|y for x in ind for y in ind}
    three={x|y for x in two for y in ind}
    assert any((1023^t) in three for t in ind)
    maximal=[t for t in sorted(three) if all((t|1<<j) not in three
             for j in range(10) if not (t>>j)&1)]
    bits=np.array([[(t>>j)&1 for j in range(10)] for t in range(1024)],dtype=int)
    legal=[bits[[t for t in sorted(tf) if not t&1<<i]] for i in range(10)]
    ne=len(edges); size=55+ne+550+100+4*ne+1
    eye=np.eye(size,dtype=np.int64); z0=np.zeros(size,dtype=np.int64)
    def sym(seq,start):
        B=np.zeros((10,10,size),dtype=np.int64)
        for k,(i,j) in enumerate(seq): B[i,j]=B[j,i]=eye[start+k]
        return B
    U=sym(pairs,0); M=sym(edges,55)
    X=np.array([sym(pairs,55+ne+55*i) for i in range(10)])
    Q=X.sum(axis=0);p=eye[-1];w=U.sum(axis=1);W=np.zeros_like(Q)
    for i in range(10):W[i,i]=w[i]
    off=605+ne
    F=eye[off:off+100].reshape(10,10,size)
    oriented=[(u,v) for i,j in edges for u,v in ((i,j),(j,i))]
    B=np.zeros_like(F);on=np.zeros_like(F)
    for k,(i,j) in enumerate(oriented):
        B[i,j]=eye[off+100+k];on[i,j]=eye[off+100+2*ne+k]
    D=M.sum(axis=(0,1)); d=B.sum(axis=1)
    if control:
        # w=(3,3,3,3,4,4,4,4,4,4)/36, P=vv^T, v=sqrt(w).
        # Thus Q=ww^T, F_ij=2 w_j/3 and X_k=w_k Q.
        v=np.array([3]*4+[4]*6,dtype=np.int64);u=np.outer(v,v)
        den=36**3
        x0=np.r_[[36*u[i,j] for i,j in pairs],[36*u[i,j] for i,j in edges],
            [v[k]*u[i,j] for k in range(10) for i,j in pairs],
            [864*v[j] for i in range(10) for j in range(10)],
            [1296*v[j] for i,j in oriented],[864*v[j] for i,j in oriented],4*den//9]
        assert len(x0)==size
    rows=[];rhs=[];tags=[];seen=set()
    def add(a,b=0,tag="base"):
        a=np.asarray(a,dtype=np.int64)
        if control:assert int(a@x0)<=int(b)*den,(tag,int(a@x0),int(b)*den)
        nz=np.flatnonzero(a)
        if not len(nz) and b>=0:return
        g=math.gcd(int(np.gcd.reduce(np.abs(a[nz]),initial=0)),abs(int(b))) or 1
        a=a//g;b=int(b)//g;key=(a[nz].tobytes(),nz.tobytes(),b)
        if key not in seen:
            seen.add(key);rows.append(csr_matrix(a.reshape(1,-1)));rhs.append(b);tags.append(tag)
    def eq(a,b=0):add(a,b);add(-a,-b)
    eq(w.sum(axis=0),1);add(-9*p,-4);add(3*D,2);add(4*p-3*D)
    for t in maximal:
        keep=np.flatnonzero(bits[t]);add(3*p+M[keep][:,keep].sum(axis=(0,1))-3*D)
    for i,j in edges:
        add(M[i,j]-U[i,j])
        if fixed:eq(M[i,j]-U[i,j])
    psds=[U,Q,W-Q,2*Q-3*M,W+2*M-Q]
    for k in range(10):
        diag=np.zeros_like(Q)
        for j in range(10):diag[j,j]=U[k,j]
        psds.extend([X[k],diag-X[k]])
    for i in range(10):
        eq(on[i].sum(axis=0)-p)
        add(4*(w.sum(axis=0)+w[i])-9*d[i])
        add(4*(w[i]+U[i,i])-9*M[i].sum(axis=0))
        add(2*w[i]-3*F[i,i])
        for j in range(10):
            if A[i,j]:
                add(B[i,j]-w[j]);add(F[i,j]-on[i,j])
                if fixed:eq(B[i,j]-w[j]);eq(on[i,j]-F[i,j])
            if fixed:eq(F[i,j]-(A[i]@Q[:,j]))
        for H,r,top in ((Q,F[i],p),(W-Q,B[i]-F[i],d[i]-p)):
            arrow=np.zeros((11,11,size),dtype=np.int64)
            arrow[0,0]=top;arrow[0,1:]=arrow[1:,0]=r;arrow[1:,1:]=H
            psds.append(arrow)
    for H in psds:
        for i in range(len(H)):
            add(-H[i,i])
            for j in range(i):
                if len(H)==11 and j!=0:continue
                add(2*H[i,j]-H[i,i]-H[j,j]);add(-2*H[i,j]-H[i,i]-H[j,j])
    def gram(Z):
        L=20;R=np.rint(L*Z).astype(np.int64); C=R@R.T
        upper=np.einsum("ij,ijk->k",C*C,U)+np.einsum("ij,ijk->k",L**4+2*L**2*C,M)
        leakage=np.einsum("ij,ijkh,ik->h",C,X,C,optimize=True)
        add(L**4*p+leakage-upper,tag="gap")
    def root(G,w0):
        s=np.sqrt(np.maximum(w0,.0001));e,v=np.linalg.eigh(s[:,None]*G*s)
        return (v*np.sqrt(np.maximum(-e,0)))/s[:,None]
    gram(root(A,np.ones(10)))
    bounds=[(0,1)]*(55+ne)+[(-1,1)]*550+[(-1,1)]*100+[(0,1)]*(4*ne+1)
    # |F_ij| <= sqrt(p*w_j), and |(w_k Q)_ij| <=1.
    if control:
        for i,T in enumerate(legal):assert np.max(np.abs(T@(F[i]@x0)))<=p@x0
        print("control",len(rows),"integer rows,",2*sum(map(len,legal)),"rewirings",flush=True)
        return
    from scipy.sparse import vstack
    for step in range(40):
        H=vstack(rows,format="csr");b=np.array(rhs,dtype=np.int64)
        sc=np.maximum(1,np.maximum(np.abs(H).max(axis=1).toarray().ravel(),np.abs(b)))
        r=linprog(np.r_[np.zeros(size),1.],
            A_ub=hstack([H.multiply((1/sc)[:,None]),-np.ones((len(b),1))],format="csr"),
            b_ub=b/sc,bounds=bounds+[(0,8)],method="highs")
        if not r.success:
            print(gid,"solver status",r.status,flush=True);return
        if r.fun>1e-8:
            L=10**14;y=[max(0,round(-float(m)*L/int(s)))
                       for m,s in zip(r.ineqlin.marginals,sc)]
            res=[0]*size;num=0;cert=[]
            for j,h in enumerate(y):
                if not h:continue
                a=rows[j];num+=h*int(b[j])
                for k,v in zip(a.indices,a.data):res[int(k)]-=h*int(v)
                cert.append((j,h))
            num+=sum(max(lo*v,hi*v) for v,(lo,hi) in zip(res,bounds))
            if num<0:
                print(gid,"fixed" if fixed else "optional","EXACT 0 <=",Fraction(num,L),
                      "round",step,"active",len(cert),
                      "types",{t:sum(tags[j]==t for j,h in cert) for t in set(tags)},
                      "sha256",hashlib.sha256(repr(cert).encode()).hexdigest(),flush=True)
                if step==0:print("base row multipliers",cert,flush=True)
                return
        x=r.x[:-1]; old=len(rows);pp=float(p@x);ff=F@x
        for i,T in enumerate(legal):
            val=T@ff[i]
            for sign in (-1,1):
                for k in np.argsort(-sign*val)[:8]:
                    if sign*val[k]>pp+1e-8:add(sign*(T[k]@F[i])-p,tag="rewire")
        for H0 in psds:
            es,vs=np.linalg.eigh(H0@x)
            for lam,v in zip(es,vs.T):
                if lam< -1e-7:
                    z=np.rint(48*v/max(abs(v))).astype(np.int64)
                    add(-np.einsum("i,ijk,j->k",z,H0,z,optimize=True),tag="PSD")
        uu=U@x;mm=M@x;xx=X@x;ww=w@x
        def fun(z):
            Z=z.reshape(10,10);C=Z@Z.T
            CX=np.einsum("ij,ijk->ik",C,xx)
            val=np.sum(uu*C*C+2*mm*C-C*CX)
            grad=(4*(uu*C+mm)-2*(CX+CX.T))@Z
            return val,grad.ravel()
        Z=root(np.clip(mm/np.maximum(uu,1e-8),0,1),ww)+.002*np.eye(10)
        o=minimize(fun,Z.ravel(),jac=True,method="L-BFGS-B",bounds=[(-2,2)]*100,
                   options={"maxiter":65})
        gram(o.x.reshape(10,10))
        if old==len(rows) or time.monotonic()-start>seconds:break
    print(gid,"fixed" if fixed else "optional","unexcluded",step,"rows",len(rows),
          "relaxed seed",np.rint(1000*ww).astype(int).tolist(),flush=True)
part=np.array([0]*4+[1]*3+[2]*3)
control=sum(int(part[i]!=part[j])<<(j*(j-1)//2+i) for j in range(10) for i in range(j))
test(control,False,True)
start=time.monotonic()
for gid,fixed in [(30634833351840,True),(35132764323840,False),(4346439257856,False),
                  (4385010472608,False),(28546486977968,False)]:
    left=245-(time.monotonic()-start)
    if left<12:break
    test(gid,fixed,seconds=min(left-6,50))
```
