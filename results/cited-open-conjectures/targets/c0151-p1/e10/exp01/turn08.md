```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools, math, time, zlib, hashlib
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix

# Invalidate turn 7: D_i there was w_i*d_i, not d_i. Summing its
# erroneous ten degree rows already contradicts total oriented mass <=2/3.
# The correct row is 4*(w_i+U_ii) <= 9*D_i. Test every generated row
# against an explicit full-support balanced tripartite equality control.
ids=[4346439257856,4385001876236,4385010472608,28546486977968,
     35132764323840,30634833351840,34200469184608,24993994715296,
     2184904627632,10956301846840,29626583478016,17041120524384]
pairs=list(itertools.combinations_with_replacement(range(10),2))
def maskid(A):
    return sum(int(A[i,j])<<(j*(j-1)//2+i) for j in range(10) for i in range(j))
part=np.array([0]*4+[1]*3+[2]*3)
control=maskid(part[:,None]!=part)
def test(gid,fixed=False):
    C=np.zeros((10,10),dtype=np.int64)
    for j in range(10):
        for i in range(j):C[i,j]=C[j,i]=(gid>>(j*(j-1)//2+i))&1
    edges=[(i,j) for i,j in pairs if C[i,j]]
    nbs=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in C]
    ind=[0];tf=[0];ii={0};tt={0}
    for t in range(1,1024):
        b=t&-t;i=b.bit_length()-1;s=t^b
        if s in ii and not (s&nbs[i]):ind.append(t);ii.add(t)
        if s in tt and (s&nbs[i]) in ii:tf.append(t);tt.add(t)
    two={a|b for a in ind for b in ind}
    three={a|b for a in two for b in ind}
    assert any((1023^t) in three for t in ind)
    maximal=[t for t in sorted(three) if all((t|(1<<i)) not in three
             for i in range(10) if not (t>>i)&1)]
    bits=np.array([[(t>>i)&1 for i in range(10)] for t in range(1024)],dtype=np.int64)
    legal=[bits[[t for t in tf if not (t>>i)&1]] for i in range(10)]
    ne=len(edges); size=165+3*ne; eye=np.eye(size,dtype=np.int64)
    def mat(seq,off):
        ret=np.zeros((10,10,size),dtype=np.int64)
        for k,(i,j) in enumerate(seq):ret[i,j]=ret[j,i]=eye[off+k]
        return ret
    U,V,R=map(lambda off:mat(pairs,off),(0,55,110))
    M,E,K=map(lambda off:mat(edges,off),(165,165+ne,165+2*ne))
    w=U.sum(axis=1);D=M.sum(axis=1);full=D.sum(axis=0)
    diag=np.zeros_like(V)
    for i in range(10):diag[i,i]=w[i]
    psds=[U,V,V-2*M,3*diag-2*V,diag-V+2*M]
    cones=[]
    for i,j in pairs:
        if C[i,j]:cones.append((M[i,j],E[i,j],K[i,j]))
        if not fixed or not C[i,j]:cones.append((U[i,j]-M[i,j],V[i,j]-E[i,j],R[i,j]))
    # Exact control scaled by 4*36^2: weights 3/36 or 4/36, H=3/2.
    if gid==control:
        v=np.where(part==0,3,4);u=v[:,None]*v
        x0=np.r_[[4*u[i,j] for i,j in pairs],[6*u[i,j] for i,j in pairs],
                 [9*(1-C[i,j])*u[i,j] for i,j in pairs],
                 [4*u[i,j] for i,j in edges],[6*u[i,j] for i,j in edges],
                 [9*u[i,j] for i,j in edges]]
    rows=[];rhs=[];seen=set();tags=[]
    def add(a,b=0,tag=None):
        a=np.asarray(a,dtype=np.int64)
        if gid==control:assert int(a@x0)<=int(b)*5184,(tag,int(a@x0),int(b)*5184)
        g=math.gcd(int(np.gcd.reduce(np.abs(a))),abs(int(b))) or 1
        a=a//g;b=int(b)//g;key=(a.tobytes(),b)
        if key not in seen:seen.add(key);rows.append(a);rhs.append(b);tags.append(tag)
    def eq(a,b=0):add(a,b);add(-a,-b)
    eq(w.sum(axis=0),1);add(3*full,2);add(-27*full,-16)
    for t in maximal:
        z=bits[t];add(3*(z@M.reshape(10,-1)).reshape(10,-1).T@z-9*full,-4)
    for i in range(10):
        eq(E[i].sum(axis=0)-w[i]);add(4*(R[i]+K[i]).sum(axis=0)-9*w[i])
        add(3*U[i,i]-2*V[i,i]);add(4*(w[i]+U[i,i])-9*D[i])
        add(4*(w.sum(axis=0)+w[i])-9*(C[i]@w))
        for j in range(10):
            for k in (0,3,6):
                add(4*((256-32*k)*w[j]+256*U[i,j])-9*(16-k)**2*(C[i]@U[:,j]))
    for i,j in edges:
        add(M[i,j]-U[i,j]);add(V[i,j]-E[i,j])
        if fixed:eq(M[i,j]-U[i,j]);eq(E[i,j]-V[i,j]);eq(R[i,j])
    for B in psds:
        for i,j in pairs:
            if i==j:add(-B[i,i]);continue
            add(2*B[i,j]-B[i,i]-B[j,j]);add(-2*B[i,j]-B[i,i]-B[j,j])
    def conecut(m,e,h,z,L):add(2*z*L*e-z*z*m-L*L*h)
    for m,e,h in cones:
        for z in (-2,-1,1,2):conecut(m,e,h,z,1)
    # Conditional Gram row valid for every subgraph: square the actual
    # zero/one adjacency entry before replacing its products by U,M.
    def gram(B,L=24):
        Z=np.rint(L*B).astype(np.int64); T=Z@Z.T
        a=np.einsum("ij,ijk->k",T*T,U)+np.einsum("ij,ijk->k",L**4+2*L**2*T,M)
        add(-9*a,-4*L**4)
    def root(G,w0):
        s=np.sqrt(np.maximum(w0,.0001))
        e,v=np.linalg.eigh(s[:,None]*G*s)
        return (v*np.sqrt(np.maximum(-e,0)))/s[:,None]
    gram(root(C,np.ones(10)))
    base=len(rows)
    bounds=[(0,3)]*size
    for j in range(55,110):bounds[j]=(-2,2)
    if gid==control:
        for i,B in enumerate(legal):
            val=B@(V[i]@x0);assert np.max(abs(val))<=w[i]@x0
        print("exact tripartite control passed",base,"base rows and",
              sum(map(len,legal))*2,"signed rewiring rows",flush=True)
        return
    for step in range(30):
        H=np.array(rows); b=np.array(rhs,dtype=np.int64)
        sc=np.maximum(1,np.maximum(np.abs(H).max(axis=1),np.abs(b)))
        r=linprog(np.r_[np.zeros(size),1.],
             A_ub=csr_matrix(np.column_stack([H/sc[:,None],-np.ones(len(b))])),
             b_ub=b/sc,bounds=bounds+[(0,10)],method="highs")
        if not r.success:
            print(gid,"solver",r.status,flush=True);return
        if r.fun>1e-8:
            L=10**14;y=[max(0,round(-float(m)*L/int(s)))
                       for m,s in zip(r.ineqlin.marginals,sc)]
            res=[0]*size;num=0;proof=[]
            for j,u in enumerate(y):
                if not u:continue
                num+=u*int(b[j]);row=H[j];nz=np.flatnonzero(row)
                for k in nz:res[k]-=u*int(row[k])
                proof.append((u,int(b[j]),[(int(k),int(row[k])) for k in nz]))
            for v,(lo,hi) in zip(res,bounds):num+=max(v*lo,v*hi)
            if num<0:
                digest=hashlib.sha256(repr(proof).encode()).hexdigest()
                print(gid,"fixed" if fixed else "optional","EXACT 0 <=",num,"/",L,
                      "round",step,"active",len(proof),"sha256",digest,flush=True)
                if step==0 and gid==ids[0]:
                    print("multipliers on base rows",[(j,u) for j,u in enumerate(y) if u])
                return
        x=r.x[:-1]; old=len(rows); vv=V@x; ww=w@x; uu=U@x; mm=M@x
        for i,B in enumerate(legal):
            val=B@vv[i]
            for sign in (-1,1):
                for k in np.argsort(-sign*val)[:6]:
                    if sign*val[k]>ww[i]+2e-8:add(sign*(B[k]@V[i])-w[i])
        for B in psds:
            es,vs=np.linalg.eigh(B@x)
            for lam,v in zip(es,vs.T):
                if lam< -1e-8:
                    z=np.rint(48*v/max(abs(v))).astype(np.int64)
                    add(-np.einsum("i,ijk,j->k",z,B,z,optimize=True))
        for m,e,h in cones:
            a,b0,c=float(m@x),float(e@x),float(h@x)
            z=round(32*np.clip(b0/max(a,1e-10),-20,20))
            if 64*z*b0-z*z*a-1024*c>1e-6:conecut(m,e,h,z,32)
        # Optimize the Gram upper witness at the relaxed pseudo-moments,
        # not at ww outer ww. Rounding Z still gives an exact valid row.
        def fun(z):
            B=z.reshape(10,10);T=B@B.T
            return np.sum(uu*T*T+2*mm*T), (4*((uu*T+mm)@B)).ravel()
        B=root(np.clip(mm/np.maximum(uu,.000001),0,1),ww)
        opt=minimize(fun,(B+.003*np.eye(10)).ravel(),jac=True,method="L-BFGS-B",
                     bounds=[(-3,3)]*100,options={"maxiter":90,"ftol":1e-11})
        gram(opt.x.reshape(10,10))
        if len(rows)==old:break
    print(gid,"fixed" if fixed else "optional","OPEN",step,len(rows),
          "relaxed seed",np.rint(1000*ww).astype(int).tolist(),flush=True)
test(control)
start=time.monotonic()
for k,gid in enumerate(ids):
    test(gid,5<=k<=7)
    if time.monotonic()-start>235:break
```
