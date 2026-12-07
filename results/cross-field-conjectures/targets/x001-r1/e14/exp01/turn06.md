```python
import os
for e in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[e] = "1"
import itertools as it
from math import gcd, isqrt, lcm
from time import monotonic
import numpy as np
import sympy as sp
from scipy.linalg import qr, cho_factor, cho_solve

reps = [
 (18,[[2,1,0,2,0,1],[0,2,1,1,2,0],[1,0,2,0,1,2],
      [2,0,1,0,-2,-1],[1,2,0,-1,0,-2],[0,1,2,-2,-1,0]]),
 (12,[[1,0,1,1,0,1],[1,1,0,1,1,0],[0,1,1,0,1,1],
      [0,1,1,0,-2,0],[1,0,1,0,0,-2],[1,1,0,-2,0,0]])]
sign = np.array([(1,)+q for q in it.product((-1,1),repeat=5)],int)
ids = np.arange(216).reshape(6,6,6)
g = np.zeros((6,6),int)
ii,jj = np.triu_indices(6,1)
g[ii,jj] = g[jj,ii] = np.arange(1,16)
i,j,y = np.indices((6,6,6)).reshape(3,-1)
a,b,h = [g[z[:,None],z] for z in (i,j,y)]
raw = (16*np.minimum(a,b)+np.maximum(a,b))*16+h
_,bins = np.unique(raw,return_inverse=True)
bins = bins.reshape(216,216)
ps = list(it.permutations(range(3)))
w = np.array([list(p)+[3+i for i in q] for p in ps for q in ps])
w = np.vstack((w,w[:,[3,4,5,0,1,2]]))

def inverse_mod(D,p):
    n = len(D)
    U = np.c_[D%p,np.eye(n,dtype=np.int64)]
    for i in range(n):
        z = np.flatnonzero(U[i:,i])
        if not len(z): return None
        j = i+z[0]
        U[[i,j]] = U[[j,i]]
        U[i] = U[i]*pow(int(U[i,i]),-1,p)%p
        c = U[:,i].copy()
        c[i] = 0
        U[:,i:] = (U[:,i:] - c[:,None]*U[i,i:])%p
    return U[:,n:]

def rational_den(y,m):
    a,b,c,d = m,y,0,1
    bound = isqrt(m//2)
    while b>bound:
        q,r = divmod(a,b)
        a,b,c,d = b,r,d,c-q*d
    if abs(d)>bound or gcd(b,d)!=1: return 1
    return abs(d)

def solve_exact(D,b):
    p = 65521
    while True:
        U = inverse_mod(D,p)
        if U is not None: break
        p = int(sp.prevprime(p))
    # Inverse-times-digit uses exact binary64 integers (<2^53).
    assert len(D)*(p-1)**2 < 2**53
    U = U.astype(float)
    m,z = 1,[0]*len(D)
    r = b.copy()
    DD = D.astype(object)
    for k in range(1,1201):
        v = (U@(r%p)).astype(np.int64)%p
        diff = r-D@v
        assert not (diff%p).any()
        r = diff//p
        z = [a+m*int(c) for a,c in zip(z,v)]
        m *= p
        if k%12: continue
        den = lcm(*(rational_den(a,m) for a in z[:5]),
                  rational_den(sum((j+1)*a for j,a in enumerate(z))%m,m))
        num = np.array([((a*den+m//2)%m)-m//2 for a in z],dtype=object)
        if np.array_equal(DD@num,b.astype(object)*den):
            return num,den,k
    raise ArithmeticError("Dixon reconstruction did not finish")

def run(d,N):
    N = np.array(N)
    t0 = monotonic()
    group = []
    for ix,iy in np.argwhere(np.all(abs(N)[w[:,None,:,None],w[None,:,None,:]]==abs(N),axis=(2,3))):
        p,q = w[ix],w[iy]
        s = (-1)**((np.arange(6)//3)*(q[0]//3))
        t = (-1)**((np.arange(6)//3)*(p[0]//3)+(p[0]//3)*(q[0]//3))
        assert np.array_equal(N,N[p[:,None],q]*s[:,None]*t)
        group.append((ids[p[:,None,None],p[None,:,None],q].ravel(),
                      (s[:,None,None]*s[None,:,None]*t).ravel()))
    ix,iy = np.unravel_index(np.unique(bins,return_index=True)[1],bins.shape)
    act = np.array([bins[p[ix],p[iy]] for p,s in group])
    sg = np.array([s[ix]*s[iy] for p,s in group])
    root = act.min(axis=0)
    orient = sg[act.argmin(axis=0),np.arange(len(root))]
    vanish = np.any((act==root)&(sg!=orient),axis=0)
    roots,orbit = np.unique(root,return_inverse=True)
    lab = orbit[bins]
    weight = (orient*(~vanish))[bins].astype(np.int64)
    tight = abs(sign@N@sign.T)==d
    assert abs(sign@N@sign.T).max()==d
    K = []
    for j,t in enumerate(sign):
        if tight[:,j].any():
            x = N@t
            U = np.vstack((np.sign(x),np.eye(6,dtype=int)[x==0]))
            K.extend(np.kron(np.kron(u,v),t) for u in U for v in U)
    K = np.array(K)
    BB,AA,ijs = [],[],[]
    for parity in (1,-1):
        L = []
        for i,j in it.combinations_with_replacement(range(6),2):
            if i==j and parity==-1: continue
            z = np.zeros((6,6),int)
            z[i,j],z[j,i] = 1,parity
            L.append(z.ravel())
        L = np.kron(np.array(L).T,np.eye(6,dtype=int))
        X = sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(K@L)).to_field()
        Y = X.nullspace().to_Matrix()
        Y = sp.Matrix([[int(v*lcm(*(int(c.q) for c in row))) for v in row] for row in Y.tolist()]).lll()
        B = L@np.array(Y.T,np.int64)
        assert not (K@B).any()
        BB.append(B)
        I,J = np.triu_indices(B.shape[1])
        ijs.append((I,J))
        data = []
        for z in range(len(roots)):
            u,v = np.where((lab==z)&(weight!=0))
            S = B[u].T@(B[v]*weight[u,v,None])
            data.append(S[I,J]*(1+(I!=J)))
        AA.append(data)
    A = np.hstack(AA)
    Tar = np.zeros((216,216),np.int64)
    Tar[0,0] = d*d
    Tar[:36,:36] -= np.outer(N.ravel(),N.ravel())
    rhs = np.zeros(len(roots),np.int64)
    np.add.at(rhs,lab.ravel(),(Tar*weight).ravel())
    _,R,rows = qr(A.T.astype(float),mode="economic",pivoting=True)
    rank = np.count_nonzero(abs(R.diagonal())>1e-8)
    rows = rows[:rank]
    _,R,cols = qr(A[rows].astype(float),mode="economic",pivoting=True)
    cols = cols[:rank]
    D = A[rows[:,None],cols]
    sc = np.concatenate([np.sqrt(1.+(i!=j)) for i,j in ijs])
    F = A[rows]/sc
    cf = cho_factor(F@F.T)
    def blocks(u):
        off=0
        for B,(i,j) in zip(BB,ijs):
            X = np.empty((B.shape[1],B.shape[1]),u.dtype)
            X[i,j]=X[j,i]=u[off:off+len(i)]
            yield X
            off+=len(i)
    u = np.zeros(A.shape[1])
    for step in range(4001):
        v = u+F.T@cho_solve(cf,rhs[rows]-F@u)
        xs = list(blocks(v/sc))
        if min(np.linalg.eigvalsh(X)[0] for X in xs)>1e-6: break
        ret = []
        for X,(i,j) in zip(blocks((2*v-u)/sc),ijs):
            ev,V = np.linalg.eigh(X)
            ret.extend(((V*np.maximum(ev,1e-5))@V.T)[i,j])
        u += sc*np.array(ret)-v
    else: raise ArithmeticError("no strict interior point")
    scale = 2**36
    base = np.rint(scale*v/sc).astype(np.int64)
    assert int(abs(A).max())*int(abs(base).max())*len(base)<2**63
    residual = scale*rhs - A@base
    print("d",d,"rank",rank,"step",step,"starting exact correction",flush=True)
    num,den,k = solve_exact(D,residual[rows])
    assert np.array_equal(A[:,cols].astype(object)@num,residual.astype(object)*den)
    ans = base.astype(object)*den
    ans[cols] += num
    denom = scale*den
    margins = []
    # Exact PSD: X - C C^T is strictly diagonally dominant with positive
    # diagonal. C is a dyadic Cholesky approximation, not an eigensolver test.
    unavg = np.zeros((216,216),dtype=object)
    for X,B in zip(blocks(ans),BB):
        Xf = np.array([[int(v)/denom for v in row] for row in X])
        C = np.rint((2**40)*np.linalg.cholesky(Xf - 2**-22*np.eye(len(X)))).astype(np.int64).astype(object)
        W = X*(2**80) - (C@C.T)*denom
        low = min(2*W[i,i]-sum(abs(y) for y in W[i]) for i in range(len(W)))
        assert low>0
        margins.append(int(low*2**24//(denom*2**80)))
        unavg += (B.astype(object)@X)@B.T.astype(object)
    # Check every original monomial, not just independent equations or orbits.
    full = np.zeros_like(unavg)
    for p,s in group:
        full += unavg[p[:,None],p]*(s[:,None]*s)
    dif = full - (denom*len(group))*Tar.astype(object)
    coeff = np.zeros(bins.max()+1,dtype=object)
    np.add.at(coeff,bins.ravel(),dif.ravel())
    assert not np.any(coeff)
    print("EXACT d",d,"bidegree (2,1), beta=1; coefficient residuals",
          len(coeff),"all zero; group",len(group),"PD blocks",[B.shape[1] for B in BB],
          "lower bounds in units 2^-24",margins,"denominator bits",denom.bit_length(),
          "Dixon steps",k,"seconds",round(monotonic()-t0,1),flush=True)

for d,N in reps:
    run(d,N)
```
