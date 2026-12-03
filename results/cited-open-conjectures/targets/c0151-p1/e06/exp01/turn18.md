```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

names = r"""I?LT]^u}W I@R|uvi{W I@T|]ni{W I@UmfF|~_ I@UmfNx~_
I@UmfVt~_ I@UmfZr~_ I@Um~Zr~? I@VdUf|~_ I@VfVe}vO I@Y]nfl}_
IGL\mrrzo IIe`}nj~? IKNJlnYyW""".split()
K = 90
rng = np.random.default_rng(180763)

# Test the simultaneous necessary inequalities at an INTERIOR maximum
# for a fixed (possibly nonmaximal) base. Boundary supports have <=9 cells.
# Normalize sum w=1, put s=s+(B), rho=lambda_max, H=B+, J=B-.
# Stationarity gives (H^2)_ii=s*w_i. Since H_ii=J_ii >= s*w_i/rho,
# the positive spectral projector has diagonal >= s*w_i/rho^2.
# Cauchy on the negative eigenspace therefore gives
# (J^2)_ii >= (s*w_i/rho)^2/(1-s*w_i/rho^2).
# As rho^2<=s and (B^2)_ii=w_i*d_i, necessarily (1-w_i)*d_i>=s.
# Every tangent to (4/9)/(1-w_i) gives a STRICT linear condition on
# any violating maximum, also with d_i enlarged to the saturation degree.
def run(name, budget):
    start = time.monotonic()
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(g)
    i,j = np.triu_indices(n)
    mult = 1+(i!=j).astype(np.int64)
    E = np.eye(n,dtype=np.int64)
    one = np.ones(n,dtype=np.int64)
    pair = lambda a,b: a[...,i]*b[...,j]+(i!=j)*a[...,j]*b[...,i]
    autos = [np.array([f[k] for k in range(n)]) for f in
             nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    oid = np.full((n,n,n),-1,dtype=int)
    lookup = {}
    ns = 0
    for t in combinations_with_replacement(range(n),3):
        if t not in lookup:
            for f in autos:
                lookup[tuple(sorted(int(f[k]) for k in t))] = ns
            ns += 1
    for u in range(n):
        for v in range(n):
            for z in range(n):
                oid[u,v,z] = lookup[tuple(sorted((u,v,z)))]
    orbit = oid[:,i,j]
    scale = np.bincount(oid.ravel(),minlength=ns).astype(float)
    linear = list(E)
    for a,b in ((0,1),(1,5),(1,3),(1,2)):
        for v in range(n):
            h = 9*(b-a)**2*A[v]-4*b*((b-2*a)*one+b*E[v])
            linear.append(h//np.gcd.reduce(abs(h)))
    L = np.array(linear)
    LN = np.max(abs(L),axis=1)
    F = {}
    def add(f):
        f = np.asarray(f,dtype=np.int64)
        d = np.gcd.reduce(abs(f))
        if d:
            f = f//d
            F[f.tobytes()] = f
    for v in range(n):
        add(4*mult-9*pair(one-E[v],A[v]))
    sets = ((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    nei = [sum(1<<x for x in g[v]) for v in range(n)]
    om = [0]*len(sets)
    for s in range(1,len(sets)):
        v = (s&-s).bit_length()-1
        om[s] = max(om[s^(1<<v)],1+om[s&nei[v]])
    assert om[-1]==3
    @lru_cache(None)
    def chi(s):
        if not s or om[s]==1:
            return int(bool(s))
        t = s
        ans = s.bit_count()
        while t:
            if t&(s&-s) and om[t]==1:
                ans = min(ans,1+chi(s^t))
                if ans==om[s]:
                    break
            t = (t-1)&s
        return ans
    for s in range(1,1<<(n-1)):
        t = ((1<<n)-1)^s
        b,c = sets[s],sets[t]
        cs,ct = chi(s),chi(t)
        a0,b0 = (6-6//om[s])*b,(6-6//om[t])*c
        cross = A[i,j]*(b[i]!=b[j])
        det = pair(4-a0,4-b0)-36*cross
        add(det)
        # For actual block positive norms a,b and their induction
        # bounds a0,b0 (unscaled notation), Q-a0>=b0, Q-b0>=a0.
        # Thus determinant gains >= ((a0²-a²)+(b0²-b²))/2.
        # Either gain may be dropped or bounded using Ando--Lin.
        ds = cs*pair(a0,a0)-72*(cs-1)*A[i,j]*b[i]*b[j]
        dt = ct*pair(b0,b0)-72*(ct-1)*A[i,j]*c[i]*c[j]
        add(2*cs*ct*det+ct*ds+cs*dt)
        if om[s]==1 or om[t]==1:
            add(2*cs*det+ds)
            add(2*ct*det+dt)
        add(4*cs*ct*mult-18*A[i,j]*(cs*ct-ct*b[i]*b[j]-cs*c[i]*c[j]))
    c = chi((1<<n)-1)
    add(4*c*mult-18*(c-1)*A[i,j])

    def gram(Z):
        H = Z@Z.T
        M = 4*K**4-9*np.maximum(H**2,(A*K*K+H)**2)
        add(mult*(M[i,j]//(K*K)))
    def spectral(w):
        s = np.sqrt(np.maximum(w,.000001))
        lam,V = np.linalg.eigh(s[:,None]*A*s)
        X = V*np.sqrt(np.maximum(-lam,0))/s[:,None]
        X /= np.maximum(1,np.linalg.norm(X,axis=1)/1.8)[:,None]
        gram(np.rint(K*X).astype(np.int64))
    spectral(np.ones(n))
    for _ in range(45):
        spectral(np.exp(rng.uniform(-2,2,n)))
    simplex = K*np.eye(3,dtype=np.int64)-K//3
    for s in range(1,len(sets)):
        if om[s]!=3:
            continue
        I = np.flatnonzero(sets[s])
        B = A[np.ix_(I,I)]
        _,c = np.unique(B,axis=0,return_inverse=True)
        if max(c)!=2 or not np.array_equal(B,c[:,None]!=c):
            continue
        for mode in range(3):
            Z = np.empty((n,3),dtype=np.int64)
            Z[I] = simplex[c]
            for v in np.flatnonzero(1-sets[s]):
                p = np.array([A[v,I[c==k]].mean() for k in range(3)])
                Z[v] = np.rint(simplex[p==0].mean(axis=0) if mode==0
                               else -(p@simplex)*(mode/2))
            gram(Z)
    F = np.array(list(F.values()))
    FN = np.max(abs(F),axis=1)
    la,lb = np.triu_indices(len(L))
    GP = pair(L[la],L[lb])
    GN = np.maximum(1,np.max(abs(GP),axis=1))
    rows, strict, seen = [],[],set()
    def lift(f,l,st):
        # Coefficients on cubic monomial orbits. Integer sums here are
        # bounded by n^3 max|f| max|l|; no coefficient rounding.
        h = np.zeros(ns,dtype=np.int64)
        np.add.at(h,orbit.ravel(),(l[:,None]*f).ravel())
        d = np.gcd.reduce(abs(h))
        if not d:
            return
        h //= d
        key = (st,h.tobytes())
        if key not in seen:
            rows.append(h)
            strict.append(st)
            seen.add(key)
    lift(F[0],one,True)
    stats = Counter()
    def exact(B,st,u):
        ids = np.flatnonzero(u>1e-10)
        C = B[ids]
        if not np.any(st[ids]):
            return None
        a = u[ids]/max(u[ids])
        for den in (1,60,3600,1000000,100000000):
            z = np.rint(den*a).astype(np.int64)
            if np.any(z[st[ids]]) and min(z.astype(object)@C.astype(object))>=0:
                return ids,z
        tight = np.flatnonzero(abs(a@C)<1e-5)
        if len(tight)<len(ids)-1 or len(ids)>145:
            return None
        _,_,p = qr(C[:,tight].T.T.astype(float),mode="economic",pivoting=True)
        T = C[:,tight[p[:len(ids)-1]]].T
        D = sp.Matrix(T.tolist()).to_DM().nullspace().to_Matrix()
        if D.rows!=1:
            return None
        z = [int(x) for x in D]
        if sum(z)<0:
            z = [-x for x in z]
        if min(z)<0 or not any(z[k] for k in np.flatnonzero(st[ids])):
            return None
        z = np.array(z,dtype=object)
        return (ids,z) if min(z@C.astype(object))>=0 else None

    for it in range(180):
        if time.monotonic()-start>budget:
            break
        B = np.array(rows)
        st = np.array(strict,dtype=bool)
        norm = np.max(abs(B),axis=1)
        res = linprog(np.r_[np.zeros(ns),1.],
                      A_ub=np.column_stack([B/norm[:,None],-st.astype(float)]),
                      b_ub=np.zeros(len(B)),A_eq=np.r_[scale,0.][None,:],b_eq=[1.],
                      bounds=[(0,None)]*ns+[(None,None)],method="highs")
        stats["LPs"] += 1
        if not res.success:
            break
        if res.fun>=-1e-10:
            ray = exact(B,st,-res.ineqlin.marginals/norm)
            if ray is not None:
                ids,z = ray
                print(name,"WHOLE at stationary maxima","monomial orbits",ns,
                      "integer ray terms",sum(x!=0 for x in z),
                      "strict terms",sum(bool(t and x) for t,x in zip(st[ids],z)),
                      "rows",len(B),dict(stats),flush=True)
                return True
        x = res.x[:ns]
        X = x[oid]
        tau = L@x[orbit]
        # All listed rows contradict a strict maximum: F*L<0 and
        # -L_a L_b L_c<0. Floating point chooses rows, never exclusions.
        old = len(rows)
        scores = (F@tau.T)/(FN[:,None]*LN)
        for k in np.argpartition(scores.ravel(),-32)[-32:]:
            a,b = np.unravel_index(k,scores.shape)
            if scores[a,b]>max(res.fun,0)+1e-10 or (res.fun<0 and scores[a,b]>=-1e-12):
                lift(F[a],L[b],True)
        scores = -(GP@tau.T)/(GN[:,None]*LN)
        for k in np.argpartition(scores.ravel(),-24)[-24:]:
            a,b = np.unravel_index(k,scores.shape)
            if scores[a,b]>1e-10:
                lift(-GP[a],L[b],True)
        # Conditional second moment matrices must be PSD for EACH
        # nonnegative linear multiplier, even after orbit averaging.
        H = (L@X.reshape(n,-1)).reshape(-1,n,n)
        lam,V = np.linalg.eigh(H/LN[:,None,None])
        for k in np.argsort(lam[:,0])[:12]:
            if lam[k,0]>=-1e-9:
                break
            v = np.rint(50*V[k,:,0]/max(abs(V[k,:,0]))).astype(np.int64)
            lift(-pair(v,v),L[k],False)
        if len(rows)==old:
            # At a zero optimum, add tied rows too, so another exact
            # dual can be found instead of accepting a numerical zero.
            scores = (F@tau.T)/(FN[:,None]*LN)
            for k in np.argsort(scores.ravel())[-100:]:
                a,b = np.unravel_index(k,scores.shape)
                if scores[a,b]>=res.fun-1e-12:
                    lift(F[a],L[b],True)
            if len(rows)==old:
                break
    print(name,"open","monomial orbits",ns,"rows",len(rows),dict(stats),flush=True)
    return False

closed = [name for name in names if run(name,15)]
print("10-cell full domains:",7+len(closed),"/ 21; newly excluded",closed,flush=True)
```
