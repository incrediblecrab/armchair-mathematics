```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

D, V = 60, 2**20
G = D*D*V

def det(X):
    if X.shape[1] == 1: return X[:,0,0]
    return sum((-1)**j*X[:,0,j]*det(np.delete(X[:,1:,:],j,axis=2))
               for j in range(X.shape[2]))

def arrangement(n):
    p = n-1
    N = np.array(list(itertools.product((0,1),repeat=p))[1:],dtype=np.int64)
    X = N[np.array(list(itertools.combinations(range(len(N)),p-1)))]
    Y = np.column_stack([(-1)**j*det(np.delete(X,j,axis=2)) for j in range(p)])
    Y = np.column_stack((Y,-Y.sum(axis=1)))
    Y = Y[np.any(Y,axis=1)]
    Y //= np.gcd.reduce(abs(Y),axis=1)[:,None]
    Y *= np.sign(Y[np.arange(len(Y)),np.argmax(Y!=0,axis=1)])[:,None]
    H = np.unique(Y,axis=0)
    S = np.array([(1,)+s for s in itertools.product((-1,1),repeat=p)])
    return S,H,abs(S@H.T)

arr = {n:arrangement(n) for n in range(3,7)}
sizes = [(3,3),(3,4),(4,4),(3,5),(4,5),(5,5),(3,6),(4,6),(5,6),(6,6)]
rng = np.random.default_rng(20261204)
def slopes(n,typ,side):
    pool = np.array([-180,-150,-120,-90,-80,-60,-45,-40,-30,-24,-20,-15,0,
                     15,20,24,30,40,45,60,80,90,120,150,180])
    lead = [-60,0,60] if typ==0 else ([-30,0,120] if side==0 else [-180,0,20])
    return np.sort(np.r_[lead,rng.choice(np.setdiff1d(pool,lead),n-3,replace=False)])

def ceilings(H,A):
    q = (H@(A*A))**2+(2*D*(H@A))**2
    roots = [math.isqrt(int(x)*V*V) for x in q]
    return np.array([s+(s*s!=int(x)*V*V) for s,x in zip(roots,q)],dtype=np.int64)

def reciprocal(H,A):
    out = []
    for j,h in enumerate(H):
        nz = np.flatnonzero(h)
        if len(nz)==2 and A[nz[0]]*A[nz[1]]==-D*D: out.append(j)
    return np.array(out,dtype=int)

def modular_rank(M,p=1009):
    M = M.copy()%p
    k = 0
    for j in range(M.shape[1]):
        nz = np.flatnonzero(M[k:,j])
        if not len(nz): continue
        i = k+nz[0]
        M[[k,i]] = M[[i,k]]
        row = M[k,j:]*pow(int(M[k,j]),-1,p)%p
        M[k+1:,j:] = (M[k+1:,j:]-M[k+1:,j,None]*row)%p
        k += 1
    return k

def certify(A,B,eps):
    n,m = len(A),len(B)
    S,H,P = arr[n]; T,J,Q = arr[m]
    na,nb = len(S),len(T)
    E = (S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E = np.vstack((E,-E))
    ra = np.tile(np.repeat(np.arange(na),nb),2)
    rb = np.tile(np.tile(np.arange(nb),na),2)
    I0,K0 = reciprocal(H,A),reciprocal(J,B)
    N = len(I0)+len(K0)
    R0 = np.zeros((n,m),dtype=int)
    R0[:,np.flatnonzero(B==0)[0]] += abs(H[I0]).sum(axis=0)
    R0[np.flatnonzero(A==0)[0],:] += abs(J[K0]).sum(axis=0)
    vals = E@R0.ravel()+P[ra[:,None],I0].sum(axis=1)+Q[rb[:,None],K0].sum(axis=1)
    assert vals.max()==2*N
    ix = np.flatnonzero(vals==2*N)
    tight = np.column_stack((E[ix],P[ra[ix,None],I0],Q[rb[ix,None],K0]))
    eq0 = np.r_[np.ones(n*m,dtype=int),np.zeros(N,dtype=int)]
    dim_upper = tight.shape[1]-modular_rank(np.vstack((tight,eq0)))
    # Lower bound N-1: the candidate vertices have distinct ray-weight coordinates.
    assert dim_upper>=N-1

    # Reserve strictly positive dual weights on every common tight row and
    # positive slack on every other ray. Solve only for the remaining dual.
    base = np.zeros(len(E),dtype=np.int64); base[ix] = eps
    pa = np.bincount(ra[ix],minlength=na)*eps
    pb = np.bincount(rb[ix],minlength=nb)*eps
    rc = (-(A[:,None]**2+B[None,:]**2)*V).ravel()-E.T@base
    ca = ceilings(H,A)-pa@P+eps
    cb = ceilings(J,B)-pb@Q+eps
    ca[I0] -= eps; cb[K0] -= eps
    target = G-int(base.sum())
    I = np.flatnonzero(abs(H).sum(axis=1)==2)
    K = np.flatnonzero(abs(J).sum(axis=1)==2)
    while True:
        mat = np.column_stack((E,P[ra[:,None],I],Q[rb[:,None],K]))
        eq = np.r_[np.ones(n*m,dtype=int),np.zeros(len(I)+len(K),dtype=int)]
        c = np.r_[rc,ca[I],cb[K]]
        r = linprog(-c/G,A_ub=mat,b_ub=np.ones(len(mat)),A_eq=eq[None,:],b_eq=[1],
                    bounds=[(None,None)]*(n*m)+[(0,None)]*(len(c)-n*m),
                    method="highs-ds",options={"dual_feasibility_tolerance":1e-10,
                                                "primal_feasibility_tolerance":1e-10})
        assert r.success,r.message
        if -r.fun>target/G+1e-9: return N,dim_upper,"proxy exceeds target"
        y = -r.ineqlin.marginals
        va = ca/G-np.bincount(ra,weights=y)@P
        vb = cb/G-np.bincount(rb,weights=y)@Q
        va[I] = -np.inf; vb[K] = -np.inf
        ia = np.flatnonzero(va>5e-11); ib = np.flatnonzero(vb>5e-11)
        if not len(ia)+len(ib): break
        I = np.r_[I,ia[np.argsort(-va[ia])[:24]]]
        K = np.r_[K,ib[np.argsort(-vb[ib])[:24]]]
    supp = np.flatnonzero(y>1e-12)
    w = np.r_[y[supp],-r.eqlin.marginals[0]]
    def verify(sol):
        den = math.lcm(*(x.denominator for x in sol))
        zz = np.array([int(x*den) for x in sol],dtype=object)
        yy,e = zz[:-1],zz[-1]
        return (min(yy,default=0)>=0 and sum(yy)+e==target*den
                and np.all(E[supp].T@yy+e==rc.astype(object)*den)
                and np.all(P[ra[supp]].T@yy>=ca.astype(object)*den)
                and np.all(Q[rb[supp]].T@yy>=cb.astype(object)*den))
    for lim in (256,8192,10**6):
        if verify([F(float(x*G)).limit_denominator(lim) for x in w]):
            return N,dim_upper,"strict exact dual"
    lhs = np.column_stack((mat[supp].T,eq))
    err = np.abs(lhs@w-c/G)
    it = np.r_[np.arange(n*m),np.flatnonzero(err[n*m:]<3e-10)+n*m]
    L = np.vstack((np.ones(len(w),dtype=int),lhs[it]))
    rhs = np.r_[target,c[it]]
    _,tri,piv = qr(L.T.astype(float),mode="economic",pivoting=True)
    rank = np.count_nonzero(abs(np.diag(tri))>1e-9)
    if rank!=len(w): return N,dim_upper,"basis deficient"
    rows = piv[:rank]
    numer,denom = sp.Matrix(L[rows].tolist()).to_DM().solve_den(
        sp.Matrix(rhs[rows].tolist()).to_DM())
    ok = verify([F(int(x),int(denom)) for x in numer.to_Matrix()])
    return N,dim_upper,("strict exact dual" if ok else "basis rejected")

for typ in range(2):
    for j,(n,m) in enumerate(sizes):
        A,B = slopes(n,typ,0),slopes(m,typ,1)
        for eps in (32,4,1):
            N,dim,status = certify(A,B,eps)
            if status=="strict exact dual": break
        print("case",10*typ+j,"CHSH vertices",N,"dimension upper",dim,
              "certificate",status,"reserved margin",str(F(eps,G)),flush=True)
```
