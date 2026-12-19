```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"
import itertools as it
from time import monotonic
import numpy as np
from scipy.linalg import qr, eigh, solve_triangular
from scipy.sparse import csr_matrix

start = monotonic()
N = np.array([[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],
              [1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]])
N = N[:,[0,2,1,3,5,4]]
sg = np.array([(1,)+q for q in it.product((-1,1), repeat=5)])
scores = sg@N@sg.T
assert np.array_equal(N,N.T) and abs(scores).max()==10
mask = [sum(1<<int(i) for i in np.flatnonzero(row)) for row in abs(scores)==10]
closed = {(1<<32)-1}
for m in mask:
    closed |= {h&m for h in closed}
rect = []
for h in sorted(closed-{0}):
    I = [i for i,m in enumerate(mask) if m&h==h]
    J = [i for i in range(32) if h>>i&1]
    if I: rect.append((I,J))

g = np.zeros((6,6),int)
ii,jj = np.triu_indices(6,1)
g[ii,jj]=g[jj,ii]=np.arange(1,16)
def span(K):
    Q,R,_ = qr(K,mode="economic",pivoting=True)
    return Q[:,:np.count_nonzero(abs(R.diagonal())>1e-8)]
def parity(n,axis):
    Z = np.arange(n*n).reshape(n,n)
    ii,jj = np.triu_indices(n,1)
    L=[]
    for s in (1,-1):
        X=np.zeros((n*n,len(ii)+(n if s==1 else 0)))
        X[Z[ii,jj],np.arange(len(ii))]=2**-.5
        X[Z[jj,ii],np.arange(len(ii))]=s*2**-.5
        if s==1: X[Z.diagonal(),len(ii)+np.arange(n)]=1
        L.append(np.kron(X,np.eye(6)) if axis=="copy" else X)
    return L
def build(pair=None):
    if pair is None:
        a,i,y=np.indices((6,6,6)).reshape(3,-1)
        x,j=a*0,y
        L=parity(6,"copy")
        K=[]
        for t in sg:
            z=N@t
            if abs(z).sum()!=10: continue
            U=np.vstack((np.sign(z),np.eye(6)[z==0])).T
            K.append(np.kron(np.kron(U,U),t[:,None]))
        K=np.hstack(K)
    else:
        aux=np.array(pair)
        n=6*len(aux)
        a,i,x,j=np.indices((len(aux),6,len(aux),6)).reshape(4,-1)
        a,x=aux[a],aux[x]
        L=parity(n,"party")
        def local(I):
            Q=span(sg[I].T)
            return np.kron(Q[aux],Q)
        K=np.hstack([np.kron(local(I),local(J)) for I,J in rect])
    A,B,C,D=[g[z[:,None],z] for z in (a,i,x,j)]
    u=16*np.minimum(A,B)+np.maximum(A,B)
    v=16*np.minimum(C,D)+np.maximum(C,D)
    label=(256*np.minimum(u,v)+np.maximum(u,v)).ravel()
    labs,ind=np.unique(label,return_inverse=True)
    H=csr_matrix((np.ones(len(ind)),(ind.ravel(),np.arange(len(ind)))),shape=(len(labs),len(ind)))
    blk=[]
    for LL in L:
        Q,R,_=qr(LL.T@K,mode="full",pivoting=True)
        V=LL@Q[:,np.count_nonzero(abs(R.diagonal())>1e-8):]
        n=V.shape[1]
        I,J=np.triu_indices(n)
        # Symmetric polynomial bins let us accumulate one triangle of the
        # unknown Gram operator; coordinates use the Frobenius metric.
        A=np.empty((len(labs),len(I)))
        for p in range(n):
            sel=I==p
            outer=(V[:,p,None,None]*V[None,:,:][:,:,J[sel]]).reshape(len(ind),-1)
            A[:,sel]=(H@outer)*np.sqrt(1.+(J[sel]!=p))
        blk.append((n,A))
    return labs,blk

def target():
    a,y=np.indices((6,6)).reshape(2,-1)
    A,B=g[a[:,None],a],g[y[:,None],y]
    k=256*np.minimum(A,B)+np.maximum(A,B)
    rhs=np.zeros(65536,dtype=np.int64)
    np.add.at(rhs,k.ravel(),-np.outer(N.ravel(),N.ravel()).ravel())
    rhs[0]+=100
    return rhs
rhs=target()
base=build()
cache={}
def test(pairs):
    for p in pairs:
        if p not in cache: cache[p]=build(p)
    items=[base]+[cache[p] for p in pairs]
    labs=np.unique(np.concatenate([z for z,b in items]))
    assert np.count_nonzero(rhs[labs])==np.count_nonzero(rhs)
    parts=[]; dims=[]
    for z,bl in items:
        ids=np.searchsorted(labs,z)
        for n,A in bl:
            W=np.zeros((len(labs),A.shape[1]))
            W[ids]=A
            parts.append(W); dims.append(n)
    A=np.hstack(parts); del parts
    b=rhs[labs].astype(float)
    rownorm=np.linalg.norm(A,axis=1)
    keep=rownorm>1e-10
    assert np.max(abs(b[~keep]),initial=0)==0
    A=A[keep]/rownorm[keep,None]
    b=b[keep]/rownorm[keep]
    Q,R,p=qr(A.T,mode="economic",pivoting=True,check_finite=False)
    r=int(np.count_nonzero(abs(R.diagonal())>2e-9))
    Q=np.asfortranarray(Q[:,:r])
    v0=Q@solve_triangular(R[:r,:r].T,b[p[:r]],lower=True)
    err=np.max(abs(A@v0-b))
    print("pairs",pairs,"dims",dims,"eq/rank",len(labs),r,"all-row affine error",err,flush=True)
    if err>1e-7: return False
    del A,R
    isets=[np.triu_indices(n) for n in dims]
    factors=[np.sqrt(1.+(i!=j)) for i,j in isets]
    offsets=np.cumsum([0]+[len(f) for f in factors])
    def block(v,k):
        n=dims[k]; i,j=isets[k]
        X=np.empty((n,n))
        X[i,j]=X[j,i]=v[offsets[k]:offsets[k+1]]/factors[k]
        return X
    u=np.zeros(len(v0))
    for k in range(1201):
        v=v0+u-Q@(Q.T@u)
        ref=2*v-u
        z=np.empty_like(ref)
        for h,((i,j),fac) in enumerate(zip(isets,factors)):
            e,V=eigh(block(ref,h),check_finite=False)
            z[offsets[h]:offsets[h+1]]=(((V*np.maximum(e,2e-5))@V.T)[i,j])*fac
        u+=z-v
        if k in (50,200,600,1200) or (k%20==0 and np.linalg.norm(z-v)<1e-3):
            mins=[float(eigh(block(v,h),eigvals_only=True,subset_by_index=(0,0))[0]) for h in range(len(dims))]
            if k in (50,200,600,1200) or min(mins)>1e-7:
                print(" iter",k,"distance",round(float(np.linalg.norm(z-v)),9),
                      "min affine eigenvalues",np.round(mins,8).tolist(),
                      "elapsed",round(monotonic()-start,1),flush=True)
            if min(mins)>1e-7: return True
        if monotonic()-start>255: return False
    return False

for pairs in [[(0,4)],[(0,2)],[(0,3)],[(3,4)],[(0,2),(3,4)],
              [(0,4),(1,3),(2,5)],[(0,1,4)]]:
    if test(pairs) or monotonic()-start>235: break
```
