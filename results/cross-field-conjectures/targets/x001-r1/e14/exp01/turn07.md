```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"
import itertools as it
from time import monotonic
import numpy as np
from scipy.linalg import qr, eigh

N = np.array([[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],
              [1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]])
N = N[:,[0,2,1,3,5,4]]
assert np.array_equal(N,N.T)
sign = np.array([(1,)+q for q in it.product((-1,1),repeat=5)],int)
scores = sign@N@sign.T
assert abs(scores).max()==10
tight = abs(scores)==10
masks = [sum(1<<int(i) for i in np.flatnonzero(row)) for row in tight]
closed = {(1<<32)-1}
for m in masks:
    closed |= {h&m for h in closed}
rect = []
for h in sorted(closed-{0}):
    rows = [i for i,m in enumerate(masks) if m&h==h]
    cols = [j for j in range(32) if h>>j&1]
    if rows:
        rect.append((rows,cols))
print("tight pairs, maximal tight rectangles:",tight.sum(),len(rect),flush=True)

g = np.zeros((6,6),int)
i,j = np.triu_indices(6,1)
g[i,j] = g[j,i] = np.arange(1,16)
def span(K):
    Q,R,_ = qr(K,mode="economic",pivoting=True)
    return Q[:,:np.count_nonzero(abs(R.diagonal())>1e-8)]
def local(vec,aux):
    Q = span(sign[vec].T.astype(float))
    return np.kron(Q[aux,:],Q)
def run(aux,steps=350):
    t0=monotonic()
    aux=np.array(aux)
    n=6*len(aux)
    Z=np.arange(n*n).reshape(n,n)
    ii,jj=np.triu_indices(n,1)
    L=[]
    for sg in (1,-1):
        X=np.zeros((n*n,len(ii)+(n if sg==1 else 0)))
        X[Z[ii,jj],np.arange(len(ii))]=2**-.5
        X[Z[jj,ii],np.arange(len(ii))]=sg*2**-.5
        if sg==1: X[Z.diagonal(),len(ii)+np.arange(n)]=1
        L.append(X)
    K=np.hstack([np.kron(local(I,aux),local(J,aux)) for I,J in rect])
    V=[]
    for X in L:
        Q,R,_=qr(X.T@K,mode="full",pivoting=True)
        V.append(X@Q[:,np.count_nonzero(abs(R.diagonal())>1e-8):])
    # Coordinates (auxiliary Alice, main Alice, auxiliary Bob, main Bob).
    ax=np.repeat(aux,6)
    bx=np.tile(np.arange(6),len(aux))
    a,b=g[ax[:,None],ax],g[bx[:,None],bx]
    vraw=16*np.minimum(a,b)+np.maximum(a,b)
    raw=(256*vraw[:,None,:,None]+vraw[None,:,None,:]).reshape(n*n,n*n)
    # The target and the unknown are invariant under exchanging parties.
    raw=np.minimum(raw,(raw%256)*256+raw//256)
    _,bins=np.unique(raw,return_inverse=True)
    bins=bins.ravel()
    mult=np.bincount(bins)
    def coeff(A):
        return np.bincount(bins,weights=A.ravel(),minlength=len(mult))
    Tar=np.zeros((n*n,n*n))
    sub=Z[:6,:6].ravel()
    Tar[np.ix_(sub,sub)]=-np.outer(N.ravel(),N.ravel())/100
    Tar[0,0]+=1
    rhs=coeff(Tar)
    X=np.zeros_like(Tar)
    history=[]
    for k in range(steps+1):
        A=X+((rhs-coeff(X))/mult)[bins].reshape(X.shape)
        Y=2*A-X
        P=np.zeros_like(A)
        ee=[]
        for v in V:
            D=v.T@Y@v
            ev,U=eigh((D+D.T)/2,check_finite=False)
            ee.append(ev[0])
            w=v@U[:,ev>0]
            P+=(w*ev[ev>0])@w.T
        delta=P-A
        res=np.linalg.norm(delta)
        X+=delta
        if k in (50,200,steps) or res<2e-11:
            history.append((k,round(float(res),11),[round(float(e),8) for e in ee]))
        if res<2e-11: break
    print("aux",list(map(int,aux)),"kernel-complement +/-",[v.shape[1] for v in V],
          "eq",len(mult),"(step,distance,preprojection minima)",history,
          "sec",round(monotonic()-t0,2),flush=True)
    return res
results=[]
for pair in it.combinations(range(6),2):
    results.append((run(pair),pair))
print("lowest distances",sorted(results)[:5],flush=True)
```
