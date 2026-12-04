```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

# Determine the WHOLE K=1 face, not just the vertex returned by a solver.
# An exact dual positive on every jointly tight sign row, with strict
# residual on every non-reciprocal ray, exposes the minimal common face.
D,V = 60,2**20
G = D*D*V
def det(X):
    if X.shape[1]==1: return X[:,0,0]
    return sum((-1)**j*X[:,0,j]*det(np.delete(X[:,1:,:],j,axis=2))
               for j in range(X.shape[2]))
def arrangement(n):
    p=n-1
    N=np.array(list(itertools.product((0,1),repeat=p))[1:],dtype=np.int64)
    X=N[np.array(list(itertools.combinations(range(len(N)),p-1)))]
    Y=np.column_stack([(-1)**j*det(np.delete(X,j,axis=2)) for j in range(p)])
    Y=np.column_stack((Y,-Y.sum(axis=1)))
    Y=Y[np.any(Y,axis=1)]
    Y//=np.gcd.reduce(abs(Y),axis=1)[:,None]
    Y*=np.sign(Y[np.arange(len(Y)),np.argmax(Y!=0,axis=1)])[:,None]
    H=np.unique(Y,axis=0)
    S=np.array([(1,)+s for s in itertools.product((-1,1),repeat=p)])
    return S,H,abs(S@H.T)
arr={n:arrangement(n) for n in range(3,7)}
sizes=[(3,3),(3,4),(4,4),(3,5),(4,5),(5,5),(3,6),(4,6),(5,6),(6,6)]
rng=np.random.default_rng(20261204)
def slopes(n,typ,side):
    pool=np.array([-180,-150,-120,-90,-80,-60,-45,-40,-30,-24,-20,-15,0,
                   15,20,24,30,40,45,60,80,90,120,150,180])
    lead=[-60,0,60] if typ==0 else ([-30,0,120] if side==0 else [-180,0,20])
    return np.sort(np.r_[lead,rng.choice(np.setdiff1d(pool,lead),n-3,replace=False)])
def ceilings(H,A):
    q=(H@(A*A))**2+(2*D*(H@A))**2
    roots=[math.isqrt(int(x)*V*V) for x in q]
    return np.array([s+(s*s!=int(x)*V*V) for s,x in zip(roots,q)],dtype=np.int64)
def reciprocal(H,A):
    pairs=[]
    for j,h in enumerate(H):
        nz=np.flatnonzero(h)
        if len(nz)==2 and A[nz[0]]*A[nz[1]]==-D*D: pairs.append(j)
    return np.array(pairs,dtype=int)

def face(A,B):
    n,m=len(A),len(B)
    S,H,P=arr[n]; T,J,Q=arr[m]
    na,nb=len(S),len(T)
    E=(S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E=np.vstack((E,-E))
    ra=np.tile(np.repeat(np.arange(na),nb),2)
    rb=np.tile(np.tile(np.arange(nb),na),2)
    I,K=reciprocal(H,A),reciprocal(J,B)
    N=len(I)+len(K)
    R0=np.zeros((n,m),dtype=int)
    R0[:,np.flatnonzero(B==0)[0]]+=abs(H[I]).sum(axis=0)
    R0[np.flatnonzero(A==0)[0],:]+=abs(J[K]).sum(axis=0)
    score=E@R0.ravel()+P[ra][:,I].sum(axis=1)+Q[rb][:,K].sum(axis=1)
    assert score.max()==2*N
    ix=np.flatnonzero(score==2*N)
    er,pa,pb=E[ix],P[ra[ix]],Q[rb[ix]]
    tight=np.column_stack((er,pa[:,I],pb[:,K]))
    eq=np.r_[np.ones(n*m,dtype=int),np.zeros(N,dtype=int)]
    gram=tight.T@tight+np.outer(eq,eq)
    dim=gram.shape[0]-sp.Matrix(gram.tolist()).rank()
    ca,cb=ceilings(H,A),ceilings(J,B)
    rc=(-(A[:,None]**2+B[None,:]**2)*V).ravel()
    # Eliminate eta=1-sum(y). Add the known tight ray equalities.
    eqmat=np.vstack(((1-er).T,pa[:,I].T,pb[:,K].T))
    rhs=np.r_[G-rc,ca[I],cb[K]]
    ia=np.setdiff1d(np.arange(len(H)),I)
    ib=np.setdiff1d(np.arange(len(J)),K)
    rest=np.vstack((pa[:,ia].T,pb[:,ib].T))
    want=np.r_[ca[ia],cb[ib]]
    # Look for uniform positive slack (normalized by number of sign rows).
    cut=np.column_stack((-rest,np.ones(len(rest))))
    nu=len(ix)
    ee=np.column_stack((eqmat,np.zeros(len(rhs))))
    # y=z+gamma/nu componentwise, with z>=0.
    ee[:,-1]=eqmat.sum(axis=1)/nu
    cut[:,-1]-=rest.sum(axis=1)/nu
    r=linprog(np.r_[np.zeros(nu),-1.0],A_eq=ee,b_eq=rhs/G,
              A_ub=cut if len(cut) else None,b_ub=-want/G if len(cut) else None,
              bounds=[(0,None)]*nu+[(0,1)],method="highs-ds",
              options={"dual_feasibility_tolerance":1e-10,"primal_feasibility_tolerance":1e-10})
    if not r.success or r.x[-1]<1e-9:
        return N,dim,"no strict dual", (r.x[-1] if r.success else r.message)
    w=r.x[:-1]+r.x[-1]/nu
    # Round all coordinates, then repair an independent square minor
    # exactly. Verify the repaired vector against every equality/inequality.
    _,rt,rows=qr(eqmat.T.astype(float),mode="economic",pivoting=True)
    rank=np.count_nonzero(abs(np.diag(rt))>1e-8)
    rows=rows[:rank]
    _,_,cols=qr(eqmat[rows].astype(float),mode="economic",pivoting=True)
    cols=cols[:rank]
    inv=sp.Matrix(eqmat[rows][:,cols].tolist()).inv()
    for precision in (2**34,2**43,2**52):
        y=np.array([round(float(x)*precision) for x in w],dtype=object)
        residual=rhs[rows].astype(object)*precision-G*(eqmat[rows]@y)
        delta=inv*sp.Matrix(residual.tolist())
        den=math.lcm(*(int(x.q) for x in delta))
        yy=y*(den*G)
        for i,v in zip(cols,delta):
            yy[i]+=int(v*den)
        scale=precision*den*G
        if min(yy)<=0 or not np.all(G*(eqmat@yy)==rhs.astype(object)*scale): continue
        slack=G*(rest@yy)-want.astype(object)*scale
        if len(slack) and min(slack)<=0: continue
        assert dim>=N-1
        return N,dim,"strict exact dual",str(F(int(min(yy)),int(scale)))
    return N,dim,"repair failed",r.x[-1]

for typ in range(2):
    for j,(n,m) in enumerate(sizes):
        A,B=slopes(n,typ,0),slopes(m,typ,1)
        print("case",10*typ+j,"(number of CHSH vertices, exact face dimension, dual, min weight):",
              face(A,B),flush=True)
```
