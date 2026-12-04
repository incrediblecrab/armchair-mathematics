```python
import os, math
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from fractions import Fraction as F

work = "/tmp/eq20_tilt_o3tz1_yg"
D, V = 60, 2**16
G = D*D*V
arr = {}
for n in range(3,7):
    with np.load(f"{work}/arr{n}.npz") as z:
        arr[n] = tuple(z[k] for k in ("S","H","P"))

def ceiling_radicals(H,A):
    q = (H @ (A*A))**2 + (2*D*(H @ A))**2
    return np.array([math.isqrt(int(x)*V*V) + (math.isqrt(int(x)*V*V)**2 != int(x)*V*V)
                     for x in q], dtype=np.int64)

def chsh(z):
    R,l,u = z["R"],z["l"],z["u"]
    if np.any(u) and not np.any(l):
        R,l,u = R.T,u,l
    if np.any(u) or np.count_nonzero(l)!=1: return False
    H = arr[R.shape[0]][1]
    h = H.T @ l
    cols = np.flatnonzero(np.any(R!=0,axis=0))
    return (len(cols)==1 and np.array_equal(R[:,cols[0]],np.abs(h))
            and np.count_nonzero(h)==2 and max(h)==-min(h)
            and 2*max(h)==int(z["den"]))

chsh_ids = []
for i in range(40):
    with np.load(f"{work}/case{i:02d}.npz") as z:
        if chsh(z): chsh_ids.append(i)
print("Exact padded half-CHSH tests:",len(chsh_ids),"/ 40; exceptions:",
      sorted(set(range(40))-set(chsh_ids)), flush=True)

def certificate(i,sgn,deltaden):
    with np.load(f"{work}/case{i:02d}.npz") as z:
        A,B = z["A"],z["B"]
    n,m = len(A),len(B)
    S,H,P = arr[n]; T,J,Q = arr[m]
    na,nb = len(S),len(T)
    E = (S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E = np.vstack((E,-E))
    PA = np.tile(np.repeat(P,nb,axis=0),(2,1))
    PB = np.tile(np.tile(Q,(na,1)),(2,1))
    rc = (-(A[:,None]**2+B[None,:]**2)*V
          + sgn*(A[:,None]*B[None,:])*(V//deltaden)).ravel()
    ca,cb = ceiling_radicals(H,A),ceiling_radicals(J,B)
    I = np.flatnonzero(np.abs(H).sum(axis=1)==2)
    K = np.flatnonzero(np.abs(J).sum(axis=1)==2)
    while True:
        mat = np.column_stack((E,PA[:,I],PB[:,K]))
        eq = np.r_[np.ones(n*m,dtype=int),np.zeros(len(I)+len(K),dtype=int)]
        c = np.r_[rc,ca[I],cb[K]]
        r = linprog(-c/G, A_ub=mat,b_ub=np.ones(len(mat)), A_eq=[eq],
                    b_eq=[1],bounds=[(None,None)]*(n*m)+[(0,None)]*(len(c)-n*m),
                    method="highs-ds",options={"dual_feasibility_tolerance":1e-10,
                                                "primal_feasibility_tolerance":1e-10})
        assert r.success,r.message
        if -r.fun > 1+1e-8: return "upper proxy crosses", -r.fun
        y = -r.ineqlin.marginals
        eta = -r.eqlin.marginals[0]
        va = ca/G - PA.T@y; vb = cb/G - PB.T@y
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
        if (min(yy,default=0)<0 or sum(yy)+e != G*den
            or np.any(E[supp].T@yy+e != rc.astype(object)*den)
            or np.any(PA[supp].T@yy < ca.astype(object)*den)
            or np.any(PB[supp].T@yy < cb.astype(object)*den)):
            return False
        path = f"{work}/cert{i:02d}_{sgn:+d}.npz"
        np.savez(path, supp=supp, Y=[str(x) for x in yy], eta=str(e),den=str(den),
                 G=G,V=V,deltaden=deltaden)
        return True
    for lim in (256,8192,10**6):
        if verify([F(float(x*G)).limit_denominator(lim) for x in w]):
            return "exact",len(supp)
    # Recover the sparse dual basis over Q; no rounded residual is accepted.
    lhs = np.column_stack((mat[supp].T,eq))
    err = np.abs(lhs@w - c/G)
    tight = np.r_[np.arange(n*m),np.flatnonzero(err[n*m:]<2e-10)+n*m]
    L = np.vstack((np.ones(len(w),dtype=int),lhs[tight]))
    rhs = np.r_[G,c[tight]]
    _,tri,piv = qr(L.T.astype(float),mode="economic",pivoting=True)
    rank = np.count_nonzero(np.abs(np.diag(tri))>1e-9)
    if rank != len(w): return "deficient dual basis",(rank,len(w))
    ix = piv[:rank]
    N = sp.Matrix(L[ix].tolist()).to_DM()
    v = sp.Matrix(rhs[ix].tolist()).to_DM()
    numer,denom = N.solve_den(v)
    sol = [F(int(x),int(denom)) for x in numer.to_Matrix()]
    return ("exact" if verify(sol) else "failed rational verification"),len(supp)

for i in range(20):
    outcomes = []
    for sign in (-1,1):
        for d in (256,4096,65536):
            status,info = certificate(i,sign,d)
            if status=="exact": break
        outcomes.append((sign,d,status,info))
    print("tie",i,"K +/- cubic/d <= 1:",outcomes,flush=True)
```
