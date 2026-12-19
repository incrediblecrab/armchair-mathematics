```python
import os, tempfile, itertools, math
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F

work = tempfile.mkdtemp(prefix="eq20_tilt_")
print("data directory:", work, flush=True)
D, V = 60, 10**8
G = D*D*V

def det(X):
    if X.shape[1] == 1:
        return X[:, 0, 0]
    return sum((-1)**j * X[:, 0, j] * det(np.delete(X[:, 1:, :], j, axis=2))
               for j in range(X.shape[2]))

def arrangement(n):
    p = n-1
    normals = np.array(list(itertools.product((0,1), repeat=p))[1:], dtype=np.int64)
    comb = np.array(list(itertools.combinations(range(len(normals)), p-1)))
    X = normals[comb]
    Y = np.column_stack([(-1)**j * det(np.delete(X, j, axis=2)) for j in range(p)])
    Y = np.column_stack((Y, -Y.sum(axis=1)))
    Y = Y[np.any(Y, axis=1)]
    Y //= np.gcd.reduce(np.abs(Y), axis=1)[:,None]
    Y *= np.sign(Y[np.arange(len(Y)), np.argmax(Y != 0, axis=1)])[:,None]
    H = np.unique(Y, axis=0)
    S = np.array([(1,)+s for s in itertools.product((-1,1), repeat=p)], dtype=np.int64)
    return S, H, np.abs(S @ H.T)

arr = {n:arrangement(n) for n in range(3,7)}
for n,(s,h,p) in arr.items():
    np.savez(os.path.join(work,f"arr{n}.npz"), S=s, H=h, P=p)
print("zero-sum rays modulo negation:", {n:len(v[1]) for n,v in arr.items()}, flush=True)

def radicals(H, A):
    q = (H @ (A*A))**2 + (2*D*(H @ A))**2
    fl = np.array([math.isqrt(int(x)*V*V) for x in q], dtype=np.int64)
    ce = fl + np.array([int(y)**2 != int(x)*V*V for x,y in zip(q,fl)])
    return np.sqrt(q.astype(float))/D**2, fl, ce

sizes = [(3,3),(3,4),(4,4),(3,5),(4,5),(5,5),(3,6),(4,6),(5,6),(6,6)]
rng = np.random.default_rng(20261204)
def slopes(n, typ, side):
    pool = np.array([-180,-150,-120,-90,-80,-60,-45,-40,-30,-24,-20,-15,0,
                     15,20,24,30,40,45,60,80,90,120,150,180])
    if typ == 3:
        return np.sort(rng.choice(pool[pool != 0], n, replace=False))
    if typ == 0:
        lead = [-60,0,60]
    elif typ == 1:
        lead = [-30,0,120] if side == 0 else [-180,0,20]
    else:
        lead = [-30,0,120] if side == 0 else [-90,0,40]
    tail = rng.choice(np.setdiff1d(pool,lead), n-3, replace=False)
    A = np.array(lead + list(tail), dtype=np.int64)
    if typ == 2:
        A += rng.choice([-2,-1,1,2], n)
    return np.sort(A)

def run(idx, A, B):
    n,m = len(A),len(B)
    S,H,P = arr[n]; T,J,Q = arr[m]
    na,nb = len(S),len(T)
    E = (S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E = np.vstack((E,-E))
    def duplicate(X): return np.tile(X,(2,1))
    PA = duplicate(np.repeat(P,nb,axis=0))
    PB = duplicate(np.tile(Q,(na,1)))
    a0,al,au = radicals(H,A); b0,bl,bu = radicals(J,B)
    rc = -(A[:,None]**2+B[None,:]**2).ravel()
    I = np.where(np.sum(np.abs(H),axis=1)==2)[0]
    K = np.where(np.sum(np.abs(J),axis=1)==2)[0]
    while True:
        mat = np.column_stack((E,PA[:,I],PB[:,K]))
        eq = np.r_[np.ones(n*m),np.zeros(len(I)+len(K))]
        c = np.r_[rc/D**2,a0[I],b0[K]]
        r = linprog(-c, A_ub=mat,b_ub=np.ones(len(mat)), A_eq=eq[None,:],
                    b_eq=[1],bounds=[(None,None)]*(n*m)+[(0,None)]*(len(c)-n*m),
                    method="highs-ds",options={"dual_feasibility_tolerance":1e-9,
                                              "primal_feasibility_tolerance":1e-9})
        assert r.success, r.message
        y = -r.ineqlin.marginals
        v1 = a0 - PA.T @ y; v2 = b0 - PB.T @ y
        v1[I] = -np.inf; v2[K] = -np.inf
        ia = np.flatnonzero(v1>1e-9); ib = np.flatnonzero(v2>1e-9)
        if not len(ia)+len(ib): break
        I = np.r_[I,ia[np.argsort(-v1[ia])[:16]]]
        K = np.r_[K,ib[np.argsort(-v2[ib])[:16]]]
    x = np.zeros(n*m+len(H)+len(J))
    x[:n*m] = r.x[:n*m]
    x[n*m+I] = r.x[n*m:n*m+len(I)]
    x[n*m+len(H)+K] = r.x[n*m+len(I):]
    fr = [F(float(z)).limit_denominator(10**5) for z in x]
    den = math.lcm(*(z.denominator for z in fr))
    assert den < 10**6, ("primal denominator", den)
    xx = np.array([int(z*den) for z in fr], dtype=np.int64)
    R = xx[:n*m].reshape(n,m)
    l,u = np.split(xx[n*m:],[len(H)])
    classical = np.abs(S @ R @ T.T)+(P@l)[:,None]+(Q@u)[None,:]
    assert R.sum()==den and min(l)>=0 and min(u)>=0 and classical.max()==den

    # Round the dual, then pay explicitly for every residual: |R_ij|<=1
    # by Fourier averaging, and sum(lambda)+sum(mu)<=1 by averaging signs.
    Y = np.maximum(0,np.rint(y*G).astype(np.int64))
    eta = round(-r.eqlin.marginals[0]*G)
    rr = rc*V - E.T@Y - eta
    dr = max(0, int(np.max(au-PA.T@Y)), int(np.max(bu-PB.T@Y)))
    hi = F(int(Y.sum())+eta+int(np.abs(rr).sum())+dr,G)
    lo = F(int(rc @ R.ravel())*V+int(al@l)+int(bl@u),G*den)
    cubic = F(int(A@R@B),D**2*den)
    assert lo <= hi
    np.savez(os.path.join(work,f"case{idx:02d}.npz"), A=A,B=B,R=R,l=l,u=u,den=den,
             Y=Y,eta=eta,lo=str(lo),hi=str(hi),cubic=str(cubic))
    # Integer endpoints below bound 10^8 (K_max-1), rounded OUTWARDS.
    print(idx,(n,m),"gap units 1e-8:",
          (math.floor((lo-1)*V),math.ceil((hi-1)*V)),
          "cubic",str(cubic),"active B,C",np.count_nonzero(l),np.count_nonzero(u),
          flush=True)

for typ in range(4):
    for j,(n,m) in enumerate(sizes):
        run(10*typ+j,slopes(n,typ,0),slopes(m,typ,1))
```
