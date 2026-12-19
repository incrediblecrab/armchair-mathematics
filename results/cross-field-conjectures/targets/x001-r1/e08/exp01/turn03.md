```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

# Each sandbox starts fresh. Regenerate the first 20 slope pairs in order.
D, V = 60, 2**16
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
    Y //= np.gcd.reduce(np.abs(Y),axis=1)[:,None]
    Y *= np.sign(Y[np.arange(len(Y)),np.argmax(Y!=0,axis=1)])[:,None]
    H = np.unique(Y,axis=0)
    S = np.array([(1,)+s for s in itertools.product((-1,1),repeat=p)])
    return S,H,np.abs(S@H.T)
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

def cert(A,B,sign,d):
    n,m = len(A),len(B)
    S,H,P = arr[n]; T,J,Q = arr[m]
    na,nb = len(S),len(T)
    E = (S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E = np.vstack((E,-E))
    ra = np.tile(np.repeat(np.arange(na),nb),2)
    rb = np.tile(np.tile(np.arange(nb),na),2)
    rc = (-(A[:,None]**2+B[None,:]**2)*V
          + sign*A[:,None]*B[None,:]*(V//d)).ravel()
    ca,cb = ceilings(H,A),ceilings(J,B)
    I = np.flatnonzero(np.abs(H).sum(axis=1)==2)
    K = np.flatnonzero(np.abs(J).sum(axis=1)==2)
    while True:
        mat = np.column_stack((E,P[ra[:,None],I],Q[rb[:,None],K]))
        eq = np.r_[np.ones(n*m,dtype=int),np.zeros(len(I)+len(K),dtype=int)]
        c = np.r_[rc,ca[I],cb[K]]
        r = linprog(-c/G,A_ub=mat,b_ub=np.ones(len(mat)),A_eq=eq[None,:],
                    b_eq=[1],bounds=[(None,None)]*(n*m)+[(0,None)]*(len(c)-n*m),
                    method="highs-ds",options={"dual_feasibility_tolerance":1e-10,
                                                "primal_feasibility_tolerance":1e-10})
        assert r.success,r.message
        if -r.fun > 1+1e-8: return ("proxy>1",float(-r.fun))
        y = -r.ineqlin.marginals
        eta = -r.eqlin.marginals[0]
        va = ca/G - np.bincount(ra,weights=y)@P
        vb = cb/G - np.bincount(rb,weights=y)@Q
        va[I] = -np.inf; vb[K] = -np.inf
        ia = np.flatnonzero(va>5e-11); ib = np.flatnonzero(vb>5e-11)
        if not len(ia)+len(ib): break
        I = np.r_[I,ia[np.argsort(-va[ia])[:24]]]
        K = np.r_[K,ib[np.argsort(-vb[ib])[:24]]]
    supp = np.flatnonzero(y>1e-12)
    w = np.r_[y[supp],eta]
    def verify(sol):
        den = math.lcm(*(x.denominator for x in sol))
        zz = np.array([int(x*den) for x in sol],dtype=object)
        yy,e = zz[:-1],zz[-1]
        return (min(yy,default=0)>=0 and sum(yy)+e==G*den
                and np.all(E[supp].T@yy+e==rc.astype(object)*den)
                and np.all(P[ra[supp]].T@yy>=ca.astype(object)*den)
                and np.all(Q[rb[supp]].T@yy>=cb.astype(object)*den))
    for lim in (256,8192,10**6):
        if verify([F(float(x*G)).limit_denominator(lim) for x in w]):
            return "exact",len(supp)
    lhs = np.column_stack((mat[supp].T,eq))
    err = np.abs(lhs@w-c/G)
    tight = np.r_[np.arange(n*m),np.flatnonzero(err[n*m:]<3e-10)+n*m]
    L = np.vstack((np.ones(len(w),dtype=int),lhs[tight]))
    rhs = np.r_[G,c[tight]]
    _,tri,piv = qr(L.T.astype(float),mode="economic",pivoting=True)
    rank = np.count_nonzero(np.abs(np.diag(tri))>1e-9)
    if rank != len(w): return "deficient",(rank,len(w))
    ix = piv[:rank]
    N = sp.Matrix(L[ix].tolist()).to_DM()
    v = sp.Matrix(rhs[ix].tolist()).to_DM()
    numer,denom = N.solve_den(v)
    sol = [F(int(x),int(denom)) for x in numer.to_Matrix()]
    return ("exact" if verify(sol) else "not verified"),len(supp)

for typ in range(2):
    for j,(n,m) in enumerate(sizes):
        A,B = slopes(n,typ,0),slopes(m,typ,1)
        # Feasible half-CHSH: use opposite reciprocal slopes on Alice and
        # slope zero on Bob. Its K is exactly 1 and its cubic is zero.
        p,q = next((int(p),int(q)) for p,q in itertools.combinations(A,2) if p*q==-D*D)
        assert 0 in B
        assert (p*p-q*q)**2+4*D*D*(p-q)**2 == (2*D*D+p*p+q*q)**2
        out = []
        for sign in (-1,1):
            for d in (256,4096,65536):
                res = cert(A,B,sign,d)
                if res[0]=="exact": break
            out.append((sign,d,*res))
        print(10*typ+j,"A,B numerators",A.tolist(),B.tolist(),
              "K +/- cubic/d <= 1:",out,flush=True)
```
