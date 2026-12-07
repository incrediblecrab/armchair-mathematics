```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
import sympy as sp
from scipy.linalg import qr
from fractions import Fraction
from itertools import product
from math import gcd

# Seek an all-ranks certificate, rather than interpreting the numerical ties
# as upper bounds. For z=s tensor t, try d^2-(z.N)^2 = z^T K z, K PSD.
# The identity then extends to every pair of unit Grams: both sides are
# affine separately in the off-diagonal Gram entries, and the sign Grams
# affinely span that space (distinct square-free Walsh characters).
S=np.array([(1,)+s for s in product((-1,1),repeat=5)],dtype=int)
Z=(S[:,None,:,None]*S[None,:,None,:]).reshape(-1,36)
edges=[(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
def matrix(q):
    N=np.zeros((6,6),dtype=int)
    for e,(a,b,o) in enumerate(edges):
        for i,j in product(range(3),repeat=2):
            N[3*a+i,3*b+j]=(-1)**(a*b)*q[3*e+(o*(j-i))%3]
    return N.ravel(),6*sum(q[:3])
def psd_exact(X):
    X=sp.Matrix(X)
    while X.rows:
        if any(x<0 for x in X.diagonal()):
            return False
        inds=[i for i in range(X.rows) if X[i,i]>0]
        if not inds:
            return X==sp.zeros(X.rows)
        i=inds[0]
        ix=[j for j in range(X.rows) if j!=i]
        c=X.extract(ix,[i])
        X=X.extract(ix,ix)-c*c.T/X[i,i]
    return True

for name,q in [('seed',(5,1,1,5,1,1,1,5,1,5,1,1)),
               ('v1',(0,0,1,0,0,1,0,0,1,1,0,0)),
               ('v2',(0,0,2,0,1,1,0,1,1,0,1,1)),
               ('v3',(0,1,2)*4)]:
    N,d=matrix(q)
    y=d*d-(Z@N)**2
    assert min(y)==0
    # Every tight z must be in ker K. Compute its orthogonal complement.
    ns=sp.Matrix(Z[y==0].tolist()).to_DM().nullspace().to_Matrix()
    B=np.array(ns.tolist(),dtype=int).reshape(-1,36)
    for i,b in enumerate(B):
        B[i]//=gcd(*map(int,b))
    h=len(B)
    print(name,"tight signs",sum(y==0),"available SOS dimensions",h,flush=True)
    if h==0:
        print("zero SOS works:",bool(np.all(y==0)),flush=True)
        continue
    F=Z@B.T
    ii,jj=np.triu_indices(h)
    C=F[:,ii]*F[:,jj]*np.where(ii==jj,1,2)
    D=np.unique(np.column_stack([C,y]),axis=0)
    D=D[D[:,-1]!=0]
    C,y0=D[:,:-1],D[:,-1]
    print("distinct nontight equations, unknowns",C.shape,flush=True)
    if len(y0)==0:
        print("exact zero certificate",flush=True)
        continue
    # If even the linear identities cannot hold, certify this by an exact
    # rank difference; otherwise try to find a positive semidefinite solution.
    E,piv=sp.Matrix(D.tolist()).to_DM().rref()
    E=E.to_Matrix()
    if D.shape[1]-1 in piv:
        print("inconsistent: exact ranks",len(piv)-1,len(piv),flush=True)
        continue
    free=[j for j in range(len(ii)) if j not in piv]
    print("exact consistent; free parameters",len(free),flush=True)
    def exactify(t,den):
        w=[sp.S.Zero]*len(ii)
        for j in free:
            a=Fraction(float(t[j])).limit_denominator(den)
            w[j]=sp.Rational(a.numerator,a.denominator)
        for i,j in enumerate(piv):
            w[j]=E[i,-1]-sum(E[i,k]*w[k] for k in free)
        X=sp.zeros(h)
        for i,j,a in zip(ii,jj,w):
            X[int(i),int(j)]=X[int(j),int(i)]=a
        return X
    def checkemit(X):
        if not psd_exact(X):
            return False
        G=sp.Matrix(F.tolist())
        val=(G*X).multiply_elementwise(G)*sp.ones(h,1)
        assert val==sp.Matrix(y.tolist())
        print("EXACT universal certificate; K=B^T X B; X in row-major upper triangle:",
              [str(X[int(i),int(j)]) for i,j in zip(ii,jj)],flush=True)
        return True
    if checkemit(exactify(np.zeros(len(ii)),1)):
        continue
    # Douglas-Rachford in Frobenius-isometric symmetric coordinates.
    weights=np.where(ii==jj,1.,np.sqrt(2.))
    A=C/weights
    P=np.linalg.pinv(A,rcond=1e-11)
    p=P@y0
    R=np.eye(len(ii))-P@A
    def pack(x): return x[ii,jj]*weights
    def unpack(x):
        G=np.zeros((h,h))
        G[ii,jj]=G[jj,ii]=x/weights
        return G
    ok=False
    for floor in (0.01,0.00001,0.):
        x=p.copy()
        for it in range(2500):
            a=p+R@x
            if it in (0,10,50,200,1000,2499):
                ev=np.linalg.eigvalsh(unpack(a))[0]
                if ev>=-1e-8:
                    for den in (48,10000,10**7):
                        if checkemit(exactify(a/weights,den)):
                            ok=True
                            break
            if ok:
                break
            L,U=np.linalg.eigh(unpack(2*a-x))
            x+=pack((U*np.maximum(L,floor))@U.T)-a
        if ok:
            break
        print("eigenvalue floor / last affine minimum eigenvalue",floor,ev,flush=True)
```
