```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import gcd
import numpy as np
import networkx as nx
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

# Reduce the simplex BEFORE fitting local Grams. In a smallest unsolved
# support every weighted degree must exceed 4n/9. Indeed, isolate cell i
# of mass h and compress any PSD lower witness X to the 2x2 matrix of
# Frobenius block norms. This matrix is PSD (||X12||_F^2 <=
# ||X11||_F ||X22||_F), with the same Frobenius norm as X. The other
# block has sqrt(s+) <= 2(n-h)/3 by induction. The compressed upper
# comparison has diagonal (0,2(n-h)/3), off-diagonal sqrt(h*d_i).
# At 2n/3 its determinant is h*(4n/9-d_i). This works after arbitrary
# deletions. Test the residual polytope by exact local PSD certificates.
names = r"""I?LTMRo~w I?LT]^u}W I@R|uvi{W I@T|]ni{W I@UR|zeyW
I@U^F^u}_ I@UmfF|~_ I@UmfNx~_ I@UmfVt~_ I@UmfZr~_ I@Um~Zr~?
I@VdUf|~_ I@VfVe}vO I@Y]nfl}_ IB]leZRx_ IFHL]Zu}O IGL\mrrzo
IHUuS~k{_ IIe`}nj~? IKLT]Zr~? IKNJlnYyW""".split()
K, SCALE = 120, 14400
rng = np.random.default_rng(167451)

def run(name, budget):
    start = time.monotonic()
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(g)
    assert max(map(len,nx.find_cliques(g)))==3
    # A universal vertex gives independent versus triangle-free blocks,
    # even after deletions and twin expansions. At Q=2(h+t)/3 the
    # determinant of the comparison is (2h-t)^2/9 identically.
    if max(A.sum(axis=1))==n-1:
        print(name,"WHOLE: independent / triangle-free PSD compression",flush=True)
        return True
    i,j = np.triu_indices(n)
    mult = 1+(i!=j).astype(int)
    m = len(i)
    E = np.eye(n,dtype=np.int64)
    baseL = np.vstack([E,9*A-4])
    bank = {}
    def add(Z):
        H = Z@Z.T
        assert np.max(abs(H))<=4*K*K
        M = (SCALE*(4*K**4-9*np.maximum(H**2,(A*K*K+H)**2)))//K**4
        f = mult*M[i,j]
        bank[f.tobytes()] = f
        return f
    def spectral(w):
        s = np.sqrt(np.maximum(w,1e-8))
        lam,V = np.linalg.eigh(s[:,None]*A*s)
        X = V*np.sqrt(np.maximum(-lam,0))/s[:,None]
        X /= np.maximum(1,np.linalg.norm(X,axis=1)/1.8)[:,None]
        return add(np.rint(K*X).astype(np.int64))
    spectral(np.ones(n))
    for _ in range(40):
        spectral(np.exp(rng.uniform(-2.5,2,n)))
    simp = K*np.eye(3,dtype=int)-K//3
    for T in combinations(range(n),3):
        if not all(A[a,b] for a,b in combinations(T,2)):
            continue
        O = [v for v in range(n) if v not in T]
        for mode in range(7):
            Z = np.empty((n,3),dtype=np.int64)
            Z[list(T)] = simp
            for v in O:
                e = A[v,list(T)]
                absent = np.flatnonzero(e==0)
                if len(absent)==1 or mode==0:
                    Z[v] = np.rint(simp[absent].mean(axis=0))
                elif mode<=3:
                    Z[v] = np.rint(-(mode/3)*(e@simp))
                else:
                    Z[v] = simp[rng.choice(absent)]
            add(Z)
    def prod(a,b):
        return a[...,i]*b[...,j]+(i!=j)*a[...,j]*b[...,i]
    def integer_ray(B,u,ng):
        ids = np.flatnonzero(u>1e-9)
        if not np.any(ids<ng):
            return False
        C = B[ids]
        v = u[ids]/max(u[ids])
        for den in (1,120,1000000,1000000000):
            z = np.rint(den*v).astype(np.int64)
            if np.any(z[ids<ng]) and np.all(z@C>=0):
                return True
        tight = np.flatnonzero(abs(v@C)<2e-6)
        if len(tight)<len(ids)-1 or len(ids)>m+1:
            return False
        _,_,p = qr(C[:,tight].astype(float),pivoting=True,mode="economic")
        D = sp.Matrix(C[:,tight[p[:len(ids)-1]]].T.tolist()).to_DM().nullspace().to_Matrix()
        if D.rows!=1:
            return False
        z = [int(x) for x in D]
        if sum(z)<0:
            z = [-x for x in z]
        if min(z)<0 or not any(t for t,k in zip(z,ids) if k<ng):
            return False
        return min(np.array(z,dtype=object)@C.astype(object))>=0
    stats = Counter()
    # Relax ww^T only to PROPOSE certificates. Accepted duals say a
    # nonzero positive sum of Gram margins dominates nonnegative products
    # of chamber inequalities and squares of rational linear forms.
    stack = [((),())]
    unresolved = []
    last = None
    while stack and time.monotonic()-start<budget:
        path,warm = stack.pop()
        L = np.vstack([baseL,np.array(path,dtype=np.int64).reshape(-1,n)])
        a,b = np.triu_indices(len(L))
        G = prod(L[a],L[b])
        F = list(warm) or [next(iter(bank.values()))]
        stats["nodes"] += 1
        closed = False
        for it in range(65):
            # Zero and entrywise-positive product rows are redundant.
            G = G[np.min(G,axis=1)<0]
            B = np.vstack([F,-G])
            norm = np.maximum(1,np.max(abs(B),axis=1))
            lp = np.column_stack([B/norm[:,None],
                                  -np.r_[SCALE/norm[:len(F)],np.zeros(len(G))]])
            res = linprog(np.r_[np.zeros(m),1.],A_ub=lp,b_ub=np.zeros(len(B)),
                          A_eq=np.r_[mult,0.][None,:],b_eq=[1.],
                          bounds=[(0,None)]*m+[(None,None)],method="highs")
            stats["LPs"] += 1
            if not res.success:
                break
            if res.fun>=-1e-9 and integer_ray(B,-res.ineqlin.marginals/norm,len(F)):
                closed = True
                stats["closed"] += 1
                break
            x = np.maximum(0,res.x[:m])
            X = np.zeros((n,n))
            X[i,j] = X[j,i] = x
            w = X.sum(axis=1)
            last = w
            lam,V = np.linalg.eigh(X)
            if lam[0]<-1e-6 and it%3!=2:
                # Any rounded direction gives a legitimate square.
                v = np.rint(24*V[:,0]/max(abs(V[:,0]))).astype(np.int64)
                cut = prod(v,v)
                if cut@x<-.001:
                    G = np.vstack([G,cut])
                    continue
            spectral(w)
            pool = np.array(list(bank.values()))
            scores = pool@x
            k = np.argmax(scores)
            if scores[k]/SCALE>res.fun+1e-7:
                F.append(pool[k])
                continue
            break
        if closed:
            continue
        if not res.success or len(path)>=20 or last is None:
            unresolved.append(path)
            continue
        # Bisect on a direction of maximal pseudo-variance. The integer
        # threshold only chooses the split; both closed halfspaces are kept.
        cov = X-np.outer(w,w)
        cand = [v for v in E]+[E[a]-E[b] for a,b in combinations(range(n),2)]
        v = max(cand,key=lambda v:v@cov@v/(v@v))
        t = int(np.rint(24*(v@w)))
        r = 24*v-t
        d = gcd(*map(int,r))
        r = tuple(map(int,r//d))
        if r in path or tuple(-z for z in r) in path:
            unresolved.append(path)
            continue
        hot = tuple(F[t] for t in np.flatnonzero(-res.ineqlin.marginals[:len(B)-len(G)]>1e-8)
                    if t<len(F)) if len(res.ineqlin.marginals)==len(B) else ()
        stack.extend([(path+(r,),hot),(path+(tuple(-z for z in r),),hot)])
    ok = not stack and not unresolved
    print(name,"WHOLE" if ok else "open","frontier",len(stack),"unresolved",len(unresolved),
          "Grams",len(bank),dict(stats),flush=True)
    if not ok and last is not None:
        w = np.maximum(1,np.rint(2000*last)).astype(np.int64)
        d = np.sqrt(w/w.sum())
        lam,V = np.linalg.eigh(d[:,None]*A*d)
        def gram(s):
            Z = np.rint(1200*V*np.sqrt(np.maximum(s*lam,0))/d[:,None]).astype(np.int64)
            return (Z@Z.T).astype(object)
        W = np.outer(w,w).astype(object)
        X = gram(1)
        L,H = int((W*A*X).sum()),int((W*X**2).sum())
        low = Fraction(L**2,int(w.sum())**2*H) if L>0 else Fraction(0)
        high = Fraction(int((W*(1200**2*A+gram(-1))**2).sum()),int(w.sum())**2*1200**4)
        print("  unresolved proposal masses",w.tolist(),"exact normalized interval",low,high,flush=True)
        if low>Fraction(4,9):
            print("  CROSSING",name,"omega=3","integer Gram",X.tolist(),"L,H",L,H,flush=True)
    return ok

closed = [name for name in names if run(name,10)]
print("10-cell new cores fully excluded",len(closed),"/ 21",closed,flush=True)
```
