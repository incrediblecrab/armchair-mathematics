```python
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
import time
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog
import sympy as sp
from sympy.polys.matrices import DomainMatrix

# Certify the proposed k=4 edges as upper bounds for k=8. Inclusion then
# handles both k's. Each certificate is a local model for the edge normal.
ts=[F(1,8),F(1,4),F(1,2),F(3,4),F(7,8)]
middle=[
 [(3969,3734,5525),(15,8,17),(63,16,65),(323,32,325),(1103,64,1105),(4223,128,4225)],
 [(15,8,17),(63,16,65),(287,32,289),(1103,64,1105)],
 [(15,8,17),(63,16,65),(323,32,325)],
 [(1659,1296,2125),(15,8,17),(25911,9504,27625),(63,16,65),(1607,192,1625)],
 [(7299,6048,9605),(15,8,17),(116319,44352,124865),(63,16,65),(7247,192,7345)]]
# Arithmetic in Q[X]/(X^4-4X^2+2), X=2cos(pi/8).
def const(x): return (F(x),F(0),F(0),F(0))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(x,c): return tuple(a*c for a in x)
def mul(x,y):
    p=[F(0)]*7
    for i,a in enumerate(x):
        for j,b in enumerate(y): p[i+j]+=a*b
    for j in (6,5,4):
        p[j-2]+=4*p[j]; p[j-4]-=2*p[j]
    return tuple(p[:4])
X=(0,1,0,0)
cs=[const(1),scale(X,F(1,2))]
for j in range(2,16):
    cs.append(add(mul(X,cs[-1]),scale(cs[-2],-1)))
assert cs[4]==const(0) and cs[8]==const(-1)
def hr(t): return (1-t*t)/(1+t*t),2*t/(1+t*t)

k=8; q=4; n=13; den=2*k*k
bits=1<<np.arange(n-1)
S=np.column_stack((np.ones(4096,int),2*((np.arange(4096)[:,None]&bits)>0)-1))
def trans(S,d,e):
    j=(d+e*np.arange(k))%k
    eq=S[:,1:1+q]; off=S[:,1+q:]
    return np.column_stack((S[:,0],np.column_stack((eq,-eq))[:,j[:q]],off[:,j]))
canon=np.arange(len(S))
for d in range(k):
    for e in (-1,1):
        canon=np.minimum(canon,(trans(S,d,e)[:,1:]>0)@bits)
reps=S[np.unique(canon)]
def transitions(r): return np.count_nonzero(r!=np.roll(r,1))
def orbitcost(s):
    f=np.r_[s[1:5],-s[1:5]]
    return (transitions(s[5:]),transitions(f),min(np.sum(f!=s[5:]),np.sum(f==s[5:])))
reps=np.array(sorted(reps,key=orbitcost))
rings=[(F(0),-1)]+[(t,p) for t in ts+[F(1)] for p in (0,1)]
def raw(s,p):
    if p==-1:
        return np.column_stack((np.full(len(s),k),np.zeros((len(s),q),int),
                                np.tile(s[:,1+q:].sum(axis=1)[:,None],(1,k))))
    return (k//2)*(s+trans(s,p,-1))
idx={}
for p in (-1,0,1):
    R=raw(S,p)
    idx[p]=np.sort(qr(R,mode="economic",pivoting=True)[2][:np.linalg.matrix_rank(R)])
oraw=[]
for s in reps:
    g=np.array([trans(s[None,:],d,e)[0] for d in range(k) for e in (-1,1)])
    D={}
    for p in (-1,0,1):
        vals,num=np.unique(raw(g,p)[:,idx[p]],axis=0,return_counts=True)
        D[p]=(vals*num[:,None]).T
    oraw.append(D)

# w_{O,j,g} lies between 0 and p_O. Its conditional Bob response is
# 2w/p_O-1. Identical reflected feature vectors have been merged.
def model(no):
    rows=[]; cols=[]; vals=[]
    owners=[]; at=1; u=no
    def insert(r,c,v):
        if v:
            rows.append(r); cols.append(c); vals.append(int(v))
    for o in range(no): insert(0,o,1)
    for _,p in rings:
        for o in range(no):
            D=oraw[o][p]
            for i,v in enumerate(-D.sum(axis=1)): insert(at+i,o,v)
            for i,j in zip(*D.nonzero()): insert(at+i,u+j,2*D[i,j])
            owners.extend([o]*D.shape[1]); u+=D.shape[1]
        at+=len(idx[p])
    H=sparse.csr_matrix((vals,(rows,cols)),shape=(at,u),dtype=np.int64)
    ow=np.array(owners)
    K=sparse.csr_matrix((-np.ones(len(ow)),(np.arange(len(ow)),ow)),shape=(len(ow),no))
    K=sparse.hstack((K,sparse.eye(len(ow))),format="csr")
    cost=np.r_[np.arange(no)/max(1,no-1),np.zeros(len(ow))]
    return H,K,ow,cost
models={}
for no in sorted(set([12,32,sum(orbitcost(s)[0]<=2 for s in reps),len(reps)])):
    models[no]=model(no)
print("sign-orbit pools",list(models),"projected equality coordinates",next(iter(models.values()))[0].shape[0],flush=True)

def target(t,ab):
    a,b=ab; h,r=hr(t)
    hA=[1]+[0]*q+[h]*k
    rA=[0]+[1]*q+[r]*k
    az=[0]+list(range(q))+list(range(k))
    Z=[const(1)]
    for tb,p in rings:
        z,v=hr(tb)
        for i in idx[p]:
            Z.append(scale(add(scale(a,hA[i]*z),
                               scale(mul(b,cs[(2*az[i]-p)%16]),rA[i]*v)),den))
    D=lcm(*(x.denominator for row in Z for x in row))
    return np.array([[int(x*D) for x in row] for row in Z],dtype=object),D

# Rigorous dyadic enclosures of the chosen real root.
L,U=18,19
base=10
for _ in range(180):
    m=L+U; base*=2; L*=2; U*=2
    if m**4-4*m*m*base**2+2*base**4<0: L=m
    else: U=m
assert U-L==1
lo=[L**j*base**(3-j) for j in range(4)]
hi=[U**j*base**(3-j) for j in range(4)]
def pos(row):
    return sum(int(a)*(lo[j] if a>=0 else hi[j]) for j,a in enumerate(row))>=0
def exact(H,ow,res,R,D,tol):
    no=len(res.x)-len(ow)
    p=res.x[:no]; w=res.x[no:]
    keep=np.flatnonzero(p>tol)
    live=np.isin(ow,keep)
    full=live & ((p[ow]-w)<=tol)
    free=np.flatnonzero(live & ~full & (w>tol))
    J=sparse.csr_matrix((np.ones(full.sum(),dtype=np.int64),
                         (np.flatnonzero(full),ow[full])),shape=(len(ow),no))
    E=sparse.hstack(((H[:,:no]+H[:,no:]@J)[:,keep], H[:,no+free])).toarray()
    dim=E.shape[1]
    if dim>E.shape[0]: return None
    ids=qr(E.T.astype(float),mode="economic",pivoting=True)[2][:dim]
    def dm(x): return DomainMatrix.from_Matrix(sp.Matrix(x.tolist())).to_dense()
    try:
        sol,sd=dm(E[ids]).solve_den(dm(R[ids]),method="rref")
    except (ValueError,sp.matrices.exceptions.NonInvertibleMatrixError):
        return None
    except Exception as exc:
        if type(exc).__name__ in ("DMNonInvertibleMatrixError","DMShapeError"): return None
        raise
    sd=int(sd)
    V=np.array([[int(z) for z in row] for row in sol.to_list()],dtype=object)
    if sd<0: sd=-sd; V=-V
    if not np.array_equal(E.astype(object)@V,sd*R): return None
    if not all(pos(row) for row in V): return None
    oindex={o:i for i,o in enumerate(keep)}
    if not all(pos(V[oindex[ow[j]]]-v) for j,v in zip(free,V[len(keep):])): return None
    return (len(keep),len(free),int((sd*D).bit_length()))

def normals(i):
    P=[(F(x,d),F(y,d)) for x,y,d in [(3,4,5),*middle[i],(1,0,1)]]
    yield (scale(add(const(5),scale(cs[2],-4)),F(1,3)),cs[2])
    for (x,y),(z,v) in zip(P,P[1:]):
        det=x*v-z*y
        yield const((v-y)/det),const((x-z)/det)
start=time.monotonic()
for ei in range(8):
    for i,t in enumerate(ts):
        N=list(normals(i))
        if ei>=len(N): continue
        if time.monotonic()-start>252:
            print("time budget reached",flush=True)
            raise SystemExit
        R,D=target(t,N[ei])
        theta=np.sqrt(2+np.sqrt(2.))
        rhs=np.array(R,float)@(theta**np.arange(4))/D
        result=None; status=[]
        for no,(H,K,ow,cost) in models.items():
            res=linprog(cost,A_ub=K,b_ub=np.zeros(len(ow)),A_eq=H,b_eq=rhs,
                        bounds=(0,None),method="highs-ds",
                        options={"time_limit":12,"primal_feasibility_tolerance":1e-9,
                                 "dual_feasibility_tolerance":1e-9})
            status.append(res.status)
            if not res.success: continue
            for tol in (2e-8,5e-10,1e-7):
                result=exact(H,ow,res,R,D,tol)
                if result: break
            if result: break
        print("k=8 t",t,"edge",ei,"pool",no,"LP statuses",status,
              "exact (active orbits,free Bob responses,denom bits)",result,flush=True)
```
