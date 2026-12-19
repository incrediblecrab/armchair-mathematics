```python
import os
for env in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[env]="1"
import itertools as it
from ctypes.util import find_library
from importlib.util import find_spec
from time import monotonic
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.sparse import coo_matrix
print("exact arithmetic:",[(x,find_library(x)) for x in ("flint","gmp","linbox","iml")],
      [(x,bool(find_spec(x))) for x in ("gmpy2","mpmath")],flush=True)

reps=[
(18,[[2,1,0,2,0,1],[0,2,1,1,2,0],[1,0,2,0,1,2],[2,0,1,0,-2,-1],[1,2,0,-1,0,-2],[0,1,2,-2,-1,0]]),
(12,[[1,0,1,1,0,1],[1,1,0,1,1,0],[0,1,1,0,1,1],[0,1,1,0,-2,0],[1,0,1,0,0,-2],[1,1,0,-2,0,0]]),
(10,[[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],[1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]])]
sign=np.array([(1,)+q for q in it.product((-1,1),repeat=5)],int)
ids=np.arange(216).reshape(6,6,6)
g=np.zeros((6,6),int)
ii,jj=np.triu_indices(6,1)
g[ii,jj]=g[jj,ii]=np.arange(1,16)
i,j,y=np.indices((6,6,6)).reshape(3,-1)
a,b,h=[g[z[:,None],z] for z in (i,j,y)]
raw=(16*np.minimum(a,b)+np.maximum(a,b))*16+h
labs,bins=np.unique(raw,return_inverse=True)
bins=bins.reshape(216,216)
ps=list(it.permutations(range(3)))
w=np.array([list(p)+[3+i for i in q] for p in ps for q in ps])
w=np.vstack((w,w[:,[3,4,5,0,1,2]]))

def construct(d,N):
    N=np.array(N)
    t0=monotonic()
    group=[]
    for ix,iy in np.argwhere(np.all(abs(N)[w[:,None,:,None],w[None,:,None,:]]==abs(N),axis=(2,3))):
        p,q=w[ix],w[iy]
        # Compensate block swaps on the CHSH sign pattern.
        s=(-1)**((np.arange(6)//3)*(q[0]//3))
        t=(-1)**((np.arange(6)//3)*(p[0]//3)+(p[0]//3)*(q[0]//3))
        assert np.array_equal(N,N[p[:,None],q]*s[:,None]*t)
        group.append((ids[p[:,None,None],p[None,:,None],q].ravel(),
                      (s[:,None,None]*s[None,:,None]*t).ravel()))
    # For each monomial, find the least monomial in its signed orbit.
    ix,iy=np.unravel_index(np.unique(bins,return_index=True)[1],bins.shape)
    act=np.array([bins[p[ix],p[iy]] for p,s in group])
    sg=np.array([s[ix]*s[iy] for p,s in group])
    root=act.min(axis=0)
    orient=sg[act.argmin(axis=0),np.arange(len(root))]
    vanish=np.any((act==root[None,:])&(sg!=orient[None,:]),axis=0)
    roots,orbit=np.unique(root,return_inverse=True)
    lab=orbit[bins]
    weight=(orient*(~vanish))[bins].astype(np.int64)
    print("d",d,"stabilizer",len(group),"monomial orbits",len(roots),"zero-sign bins",int(vanish.sum()),flush=True)
    tight=abs(sign@N@sign.T)==d
    K=[]
    for j,t in enumerate(sign):
        if tight[:,j].any():
            x=N@t
            U=np.vstack((np.sign(x),np.eye(6,dtype=int)[x==0]))
            K.extend(np.kron(np.kron(u,v),t) for u in U for v in U)
    K=np.array(K)
    BB=[]
    AA=[]
    for parity in (1,-1):
        L=[]
        for i,j in it.combinations_with_replacement(range(6),2):
            if i==j and parity==-1: continue
            z=np.zeros((6,6),int)
            z[i,j],z[j,i]=1,parity
            L.append(z.ravel())
        L=np.kron(np.array(L).T,np.eye(6,dtype=int))
        X=sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(K@L)).to_field()
        Y=X.nullspace().to_Matrix()
        Y=sp.Matrix([[int(v*sp.ilcm(1,*(sp.denom(c) for c in row))) for v in row] for row in Y.tolist()])
        # LLL makes exact coefficient matching better conditioned and much sparser.
        Y=Y.lll()
        B=L@np.array(Y.T,np.int64)
        assert not (K@B).any()
        BB.append(B)
        I,J=np.triu_indices(B.shape[1])
        data=[]
        for z in range(len(roots)):
            u,v=np.where((lab==z)&(weight!=0))
            S=B[u].T@(B[v]*weight[u,v,None])
            assert np.array_equal(S,S.T)
            data.append(S[I,J]*(1+(I!=J)))
        AA.append(np.array(data))
        print("basis",B.shape[1],"max",abs(B).max(),"eq matrix max",abs(AA[-1]).max(),flush=True)
    A=np.hstack(AA)
    # Exact RHS in units of d^2: put the constant at a single diagonal
    # and the target on Alice auxiliary index 0; orbit sums need no division.
    Tar=np.zeros((216,216),np.int64)
    Tar[0,0]=d*d
    Tar[:36,:36]-=np.outer(N.ravel(),N.ravel())
    rhs=np.zeros(len(roots),np.int64)
    np.add.at(rhs,lab.ravel(),(Tar*weight).ravel())
    _,R,rows=qr(A.T.astype(float),mode="economic",pivoting=True)
    rank=np.count_nonzero(abs(R.diagonal())>1e-8)
    _,R,cols=qr(A[rows[:rank]].astype(float),mode="economic",pivoting=True)
    D=A[rows[:rank,None],cols[:rank]]
    print("equations",A.shape,"numerical rank",rank,"selected minor cond",np.linalg.cond(D),
          "system density",np.count_nonzero(A)/A.size,"time",round(monotonic()-t0,2),flush=True)
    # Initial least-norm affine solution in the rational coordinates.
    b=rhs[rows[:rank]]
    A1=A[rows[:rank]].astype(float)
    H=A1@A1.T
    from scipy.linalg import cho_factor,cho_solve
    Ch=cho_factor(H)
    def aff(u):
        return u+A1.T@cho_solve(Ch,b-A1@u)
    sizes=[B.shape[1] for B in BB]
    ijs=[np.triu_indices(z) for z in sizes]
    def blocks(u):
        ret=[];off=0
        for n,(i,j) in zip(sizes,ijs):
            X=np.zeros((n,n))
            X[i,j]=X[j,i]=u[off:off+len(i)]
            ret.append(X); off+=len(i)
        return ret
    # Scale off-diagonal variables so Euclidean projection agrees with Frobenius.
    sc=np.concatenate([np.sqrt(1.+(i!=j)) for i,j in ijs])
    A1/=sc
    Ch=cho_factor(A1@A1.T)
    def project(u,floor):
        ret=[];mins=[]
        for X,(i,j) in zip(blocks(u/sc),ijs):
            e,V=np.linalg.eigh(X)
            mins.append(float(e[0]))
            ret.extend(((V*np.maximum(e,floor))@V.T)[i,j])
        return sc*np.array(ret),mins
    u=np.zeros(A.shape[1])
    for step in range(1801):
        v=aff(u)
        z,mins=project(2*v-u,1e-5)
        u+=z-v
        if step in (50,400,1800) or np.linalg.norm(z-v)<1e-9:
            feasible=blocks(v/sc)
            print("step",step,"affine all rows residual",np.max(abs(A@(v/sc)-rhs)),
                  "affine block minima",[round(np.linalg.eigvalsh(X)[0],9) for X in feasible],
                  "distance",np.linalg.norm(z-v),flush=True)
        if all(np.linalg.eigvalsh(X)[0]>1e-7 for X in blocks(v/sc)):
            print("strict affine point at",step,flush=True)
            break
        if d==10 and step>=400: break
for d,N in reps:
    construct(d,N)
```
