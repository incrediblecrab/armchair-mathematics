```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, time, math, hashlib, zlib, base64
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# One LP covers every spanning subgraph of a specified completion C.
# Normalize H_ij=(S_+)_ij/sqrt(w_i*w_j)/p. Then H is symmetric,
# sum_N(i) w_j H_ij=1 and sum_j w_j H_ij^2=1/p <= 9/4.
# On any optional pair, rewiring implies H_ij>=0 if present and <=0
# if absent (delete/add just that edge). Split its mass accordingly.
ids=[4346439257856,4385001876236,4385010472608,28546486977968,
     35132764323840,30634833351840,34200469184608,24993994715296]
def test(gid,optional=True):
    n=10
    C=np.zeros((n,n),dtype=int)
    for j in range(n):
        for i in range(j):
            C[i,j]=C[j,i]=(gid>>(j*(j-1)//2+i))&1
    pairs=list(itertools.combinations_with_replacement(range(n),2))
    edges=[(i,j) for i,j in pairs if C[i,j]]
    tris=[(1<<i)|(1<<j)|(1<<k) for i,j,k in itertools.combinations(range(n),3)
          if C[i,j]*C[i,k]*C[j,k]]
    tf=[t for t in range(1024) if not any(t&m==m for m in tris)]
    ind=[t for t in range(1024) if all(not ((t>>i)&(t>>j)&1) for i,j in edges)]
    inds=set(ind)
    def col3(t):
        return any((t^a^b) in inds for a in ind if a&t==a
                   for b in ind if b&(t^a)==b)
    assert any(col3(1023^a) for a in ind)  # p <= (3/4)*(2/3)=1/2
    good=[t for t in range(1024) if col3(t)]
    good=[t for t in good if not any(t!=s and t&s==t for s in good)]
    size=3*55+3*len(edges); eye=np.eye(size,dtype=np.int64)
    def mat(seq,off):
        ret=np.zeros((10,10,size),dtype=np.int64)
        for k,(i,j) in enumerate(seq):
            ret[i,j]=ret[j,i]=eye[off+k]
        return ret
    U=mat(pairs,0)                  # w_i w_j
    V=mat(pairs,55)                 # w_i w_j H_ij
    R=mat(pairs,110)                # absent-pair contribution to U_ij H_ij^2
    M=mat(edges,165)                # present-pair contribution to U_ij
    E=mat(edges,165+len(edges))     # present-pair contribution to V_ij
    K=mat(edges,165+2*len(edges))   # present-pair contribution to U_ij H_ij^2
    w=U.sum(axis=1); D=M.sum(axis=1); full=M.sum(axis=(0,1))
    rows=[]; rhs=[]; seen=set()
    def add(a,b=0):
        a=np.asarray(a,dtype=np.int64)
        nz=np.flatnonzero(a)
        if not len(nz) and b>=0:return
        g=math.gcd(int(np.gcd.reduce(np.abs(a[nz]),initial=0)),abs(int(b))) or 1
        a=a//g;b=int(b)//g
        key=(a.tobytes(),b)
        if key not in seen:
            rows.append(a);rhs.append(b);seen.add(key)
    def eq(a,b=0):add(a,b);add(-a,-b)
    eq(w.sum(axis=0),1)
    add(3*full,2);add(-27*full,-16)
    for t in good:
        G=[i for i in range(10) if t>>i&1]
        # Interlacing and Ando-Lin on the induced 3-colorable support.
        add(3*M[G][:,G].sum(axis=(0,1))-9*full,-4)
    for i in range(10):
        eq(E[i].sum(axis=0)-w[i])
        add(4*(R[i]+K[i]).sum(axis=0)-9*w[i])
        add(3*U[i,i]-2*V[i,i])
        add(4*w.sum(axis=0)+4*w[i]-9*D[i])
        for j in range(10):
            # Multiply the tangent degree cut by w_j; here using completion
            # neighborhoods avoids third-order variables for optional edges.
            for k in (0,3,6):
                add(4*((256-32*k)*w[j]+256*U[i,j])
                    -9*(16-k)**2*(C[i]@U[:,j]))
    for i,j in edges:
        add(M[i,j]-U[i,j]);add(V[i,j]-E[i,j])
        if not optional:
            eq(M[i,j]-U[i,j]);eq(E[i,j]-V[i,j]);eq(R[i,j])
    # Box [-8,8] for V, [0,8] otherwise: the row-energy bound
    # gives |V_ij|<=3/2, and each true R,K is <=9/4.
    bounds=[(0,8)]*size
    for i in range(55,110):bounds[i]=(-8,8)
    diag=np.zeros_like(V)
    for i in range(10):diag[i,i]=w[i]
    # V and V-2M PSD since H represents S_+/p, and 2 <= 1/p.
    # 3W-2V PSD by rho<=2/3; W-(V-2M) PSD by lambda_min>=-1/2.
    # The latter follows from the positive/negative sign partition of a
    # unit Rayleigh vector and weighted complete bipartite norm <=1/2.
    psds=[U,V,V-2*M,3*diag-2*V,diag-V+2*M]
    def qcut(B,z):add(-np.einsum("i,ijk,j->k",z,B,z,optimize=True))
    for B in psds:
        for i,j in pairs:
            if i==j:add(-B[i,i]);continue
            add(2*B[i,j]-B[i,i]-B[j,j])
            add(-2*B[i,j]-B[i,i]-B[j,j])
    cones=[]
    for i,j in pairs:
        if C[i,j]:cones.append((M[i,j],E[i,j],K[i,j]))
        if optional or not C[i,j]:cones.append((U[i,j]-M[i,j],V[i,j]-E[i,j],R[i,j]))
    def cone(m,e,h,z,L):add(2*z*L*e-z*z*m-L*L*h)
    for m,e,h in cones:
        for z in (-2,-1,1,2):cone(m,e,h,z,1)
    # Separate all legal subset rows, not just maximal triangle-free sets.
    # For optional completions these are common legal rows; for fixed cores
    # they are exactly the requested set.
    legal=[]
    for i in range(10):
        masks=[t for t in tf if not (t>>i)&1]
        bits=np.array([[(t>>j)&1 for j in range(10)] for t in masks],dtype=np.int64)
        legal.append(bits)
    for step in range(55):
        H=np.array(rows); b=np.array(rhs,dtype=np.int64)
        sc=np.maximum(1,np.maximum(np.abs(H).max(axis=1),np.abs(b)))
        Hp=np.column_stack([H,-sc])
        r=linprog(np.r_[np.zeros(size),1.],A_ub=csr_matrix(Hp/sc[:,None]),
                  b_ub=b/sc,bounds=bounds+[(0,8)],method="highs")
        if not r.success:
            print(gid,optional,"solver status",r.status,flush=True);return
        if r.fun>1e-8:
            L=10**14;y=[max(0,round(-float(m)*L/int(s)))
                        for m,s in zip(r.ineqlin.marginals,sc)]
            res=[0]*size+[-L]; num=0; proof=[]
            for j,u in enumerate(y):
                if not u:continue
                num+=u*int(b[j]);row=Hp[j]
                nz=np.flatnonzero(row)
                for k in nz:res[k]-=u*int(row[k])
                proof.append((u,int(b[j]),[(int(k),int(row[k])) for k in nz]))
            for v,(lo,hi) in zip(res,bounds+[(0,8)]):num+=max(v*lo,v*hi)
            if num<0:
                cert=zlib.compress(repr((gid,optional,L,size,proof)).encode(),9)
                print(gid,"optional" if optional else "fixed","EXACT -t <=",num,"/",L,
                      "round",step,"active",len(proof),"bytes",len(cert),
                      "sha256",hashlib.sha256(cert).hexdigest(),flush=True)
                if gid==ids[0] and len(cert)<8000:
                    print("proof-zlib-base85",base64.b85encode(cert).decode(),flush=True)
                return
        x=r.x[:-1]; old=len(rows); vv=V@x; ww=w@x
        for i,B in enumerate(legal):
            val=B@vv[i]
            for sign in (-1,1):
                for k in np.argsort(-sign*val)[:6]:
                    if sign*val[k]>ww[i]+2e-8:add(sign*(B[k]@V[i])-w[i])
        for B in psds:
            es,vs=np.linalg.eigh(B@x)
            for lam,v in zip(es,vs.T):
                if lam< -1e-8:qcut(B,np.rint(48*v/max(abs(v))).astype(np.int64))
        for m,e,h in cones:
            a,b0,c=float(m@x),float(e@x),float(h@x)
            z=round(32*np.clip(b0/max(a,1e-10),-20,20))
            if 64*z*b0-z*z*a-1024*c>1e-6:cone(m,e,h,z,32)
        if len(rows)==old:break
    print(gid,optional,"OPEN",step,"rows",len(rows),"seed",np.rint(1000*ww).astype(int).tolist(),
          flush=True)

start=time.monotonic()
for k,gid in enumerate(ids):
    test(gid,k<5)
    if time.monotonic()-start>235:break
```
