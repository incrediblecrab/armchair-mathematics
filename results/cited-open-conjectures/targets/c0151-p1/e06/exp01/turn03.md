```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import permutations, combinations
from fractions import Fraction as F
from math import gcd, lcm, factorial
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import minimize
from sympy.polys.matrices.exceptions import DMNonInvertibleMatrixError

names = ("G@vnno","GF~nfK","GXJGn{","G^TmT[","GhNvS{","GhUkf{","GnTNL{","GpUKf{")
rng = np.random.default_rng(81503)
K = 1800

# Collapse false twins in the SATURATION, not in the graph being bounded.
# For an edge of the reduced base use max(Yij^2,(1+Yij)^2).
# Thus copying a Gram row to every cell of a twin class is valid for
# EVERY spanning subgraph, even when deleting edges destroys all twins.
cores = []
for name in names:
    g = nx.from_graph6_bytes(name.encode())
    classes = {}
    for i in g:
        classes.setdefault(tuple(sorted(g[i])), []).append(i)
    reps = [v[0] for v in classes.values()]
    h = nx.from_numpy_array(nx.to_numpy_array(g, nodelist=reps, dtype=int))
    for h0, sources in cores:
        if nx.is_isomorphic(h, h0):
            sources.append(name)
            break
    else:
        cores.append((h, [name]))
cores.sort(key=lambda t: len(t[0]))
print("Reduced saturation cores:", [(len(h), s) for h,s in cores], flush=True)

def spectral_factor(A, w, sign):
    d = np.sqrt(w)
    eig, V = np.linalg.eigh(d[:,None]*A*d)
    return (V*np.sqrt(np.maximum(sign*eig,0))) / d[:,None]

def anchors(A):
    # The longest leading complete <=3-partite support. If it has three
    # parts, pin it to the EXACT equilateral Gram; this avoids rounding
    # away a true equality on a face of the cone.
    c = []
    for i in range(len(A)):
        for t in range(min(3,max(c,default=-1)+2)):
            if all(A[i,j] == (c[j]!=t) for j in range(i)):
                c.append(t)
                break
        else:
            break
    return c if len(set(c))==3 else []

def fitted(A, decay, pin=True):
    n = len(A)
    R = np.tril(np.ones((n,n))) / np.arange(1,n+1)[:,None]
    X = spectral_factor(A, decay**np.arange(n), -1)
    free = np.ones_like(X, dtype=bool)
    c = anchors(A) if pin else []
    if c:
        b = len(c)
        simplex = np.eye(3)-np.ones((3,3))/3
        target = np.zeros((b,n))
        target[:,:3] = simplex[c]
        u,_,vt = np.linalg.svd(X[:b].T@target)
        X = X@(u@vt)
        X[:b] = target
        free[:b] = False
        for i in range(b,n):
            touched = {c[j] for j in range(b) if A[i,j]}
            if len(touched)==2:
                X[i,:3] = simplex[(set(range(3))-touched).pop()]
                free[i,:3] = False
    yield X.copy()
    if not free.any():
        return
    X[free] += rng.normal(0,.018,free.sum())
    diagidx = np.diag_indices(n)
    def loss(v):
        X[free] = v
        Y = X@X.T
        # Select the worse residual for a present/absent edge.
        E = Y + A*(Y >= -.5)
        C = R@(E*E)@R.T - 4/9
        # Sufficient copositivity test: keep the diagonal and only the
        # adverse off-diagonals, and make that matrix diagonally dominant.
        W = (C > 0).astype(float)
        W[diagidx] = 1
        z = np.maximum(0,(C*W).sum(axis=1)+.0007)
        J = z[:,None]*W
        D = R.T@(J+J.T)@R
        return float(z@z), (4*((D*E)@X))[free]
    opt = minimize(loss, X[free].copy(), jac=True, method="L-BFGS-B",
                   options={"maxiter":120,"ftol":1e-17,"gtol":1e-10,"maxls":24})
    X[free] = opt.x
    yield X.copy()
    # Optional snapping is only a proposal; all acceptances are integral.
    nearest = np.rint(6*X)/6
    yield np.where(abs(X-nearest)<.008,nearest,X)

def margin(A, X):
    V = np.rint(K*X).astype(np.int64)
    if np.max((V*V).sum(axis=1)) > 4*K*K:
        return None
    Y = V@V.T
    M = 4*K**4 - 9*np.maximum(Y**2,(A*K*K+Y)**2)
    return V,M

def integral_test(C):
    Z = np.minimum(C,0)
    np.fill_diagonal(Z, C.diagonal())
    n = len(C)
    if np.all(Z.sum(axis=1)>=0):
        return np.ones(n,dtype=np.int64)
    # A positive diagonal scaling is just as rigorous as ordinary
    # diagonal dominance. Floating point proposes d; Z d >= 0 is exact.
    active = np.flatnonzero(C.diagonal()>0)
    if np.any(C.diagonal()<0) or not len(active):
        return None
    zero = np.flatnonzero(C.diagonal()==0)
    if len(zero) and np.any(Z[zero]<0):
        return None
    try:
        v = np.linalg.solve(Z[np.ix_(active,active)].astype(float),
                            np.ones(len(active)))
    except np.linalg.LinAlgError:
        return None
    if not np.all(v>0):
        return None
    d = np.ones(n,dtype=np.int64)
    d[active] = np.maximum(1,np.rint(128*v/v.max())).astype(np.int64)
    return d if np.all(Z@d>=0) else None

def exact_peak(M):
    # Minimize the margin exactly on ONE ordered simplex. In prefix-ray
    # coordinates x>=0 the normalization is s.x=1. A minimum has a
    # minimal support on which the bordered stationary system is
    # nonsingular: any flat tangent can be followed to a smaller face.
    n = len(M)
    R = np.tril(np.ones((n,n),dtype=np.int64))
    T = (R@M@R.T).tolist()
    s = list(range(1,n+1))
    value, point = None,None
    for k in range(1,n+1):
        for I in combinations(range(n),k):
            if any(s[j]**2*T[i][i]+s[i]**2*T[j][j]-2*s[i]*s[j]*T[i][j]<=0
                   for i,j in combinations(I,2)):
                continue
            if k==1:
                x = [F(1,s[I[0]])]
                v = x[0]**2*T[I[0]][I[0]]
            else:
                H = sp.Matrix([[T[i][j] for j in I]+[-s[i]] for i in I]
                              + [[s[j] for j in I]+[0]])
                try:
                    num,den = H.to_DM().solve_den(sp.Matrix([0]*k+[1]).to_DM())
                except DMNonInvertibleMatrixError:
                    continue
                sol = [F(int(z),int(den)) for z in num.to_Matrix()]
                x,v = sol[:-1],sol[-1]
                if min(x)<=0:
                    continue
            if value is None or v<value:
                value = v
                point = [sum((z for i,z in zip(I,x) if j<=i),F(0)) for j in range(n)]
    return F(4,9)-value/(9*K**4),point

def diagnose(A,p):
    Ap = A[np.ix_(p,p)]
    best = None
    for X in fitted(Ap,.72):
        cert = margin(Ap,X)
        if cert is None:
            continue
        upper,w = exact_peak(cert[1])
        if best is None or upper<best[0]:
            best = upper,w,cert[0]
    if best is None:
        return
    upper,w,V = best
    den = lcm(*(x.denominator for x in w))
    wp = [int(x*den) for x in w]
    div = gcd(*wp)
    wp = [x//div for x in wp]
    pos = np.flatnonzero(wp)
    As = Ap[np.ix_(pos,pos)]
    wi = [wp[i] for i in pos]
    n = sum(wi)
    omega = max(map(len,nx.find_cliques(nx.from_numpy_array(As))))
    # PSD lower witness on the actual blow-up: repeat factor row i on
    # each of its wi copies. Compute L,H with Python integers.
    Z = np.rint(K*spectral_factor(As,np.array([x/n for x in wi]),1)).astype(np.int64)
    Z = Z.astype(object)
    H = Z@Z.T
    L = sum(wi[i]*wi[j]*int(As[i,j])*int(H[i,j])
            for i in range(len(wi)) for j in range(len(wi)))
    T = sum(wi[i]*wi[j]*int(H[i,j])**2
            for i in range(len(wi)) for j in range(len(wi)))
    lower = F(L*L,T*n*n) if L>0 and T else F(0)
    print("  one remaining order",tuple(map(int,p)),"integer masses IN THAT ORDER",wp,
          "exact max robust U over order",str(upper),"actual support omega",omega,
          "exact normalized PSD lower at that maximizer",str(lower),flush=True)
    if lower>F((omega-1)**2,omega**2):
        print("  CROSSING: ordered support adjacency",As.tolist(),"weights",wi,
              "integer Gram factor",Z.tolist(),"L,H",L,T,flush=True)

for h,sources in cores:
    start = time.monotonic()
    n = len(h)
    A = nx.to_numpy_array(h,dtype=np.int64)
    autos = [tuple(f[i] for i in range(n))
             for f in nx.isomorphism.GraphMatcher(h,h).isomorphisms_iter()]
    seen, orders = set(), []
    for p in permutations(range(n)):
        if p not in seen:
            orders.append(p)
            seen.update(tuple(f[i] for i in p) for f in autos)
    orders = np.array(orders,dtype=np.int64)
    rng.shuffle(orders)
    masks = np.bitwise_or.accumulate(1<<orders,axis=1)
    subsets = ((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    sizes = subsets.sum(axis=1)
    divisors = np.maximum(1,sizes[:,None]*sizes)
    open_ = np.ones(len(orders),dtype=bool)
    accepted = attempted = 0
    for idx,p in enumerate(orders):
        if not open_[idx]:
            continue
        if time.monotonic()-start > 219/len(cores):
            break
        attempted += 1
        Ap = A[np.ix_(p,p)]
        R = np.tril(np.ones((n,n),dtype=np.int64))
        outer = np.outer(np.arange(1,n+1),np.arange(1,n+1))
        for decay,pin in ((.76,True),(.43,True),(.91,False)):
            for X in fitted(Ap,decay,pin):
                cert = margin(Ap,X)
                if cert is None:
                    continue
                V,M = cert
                # Floor division gives a rigorous entrywise LOWER bound
                # on each normalized prefix-pair margin, including zeros.
                d = integral_test((R@M@R.T)//outer)
                if d is None:
                    continue
                accepted += 1
                orig = np.empty_like(M)
                orig[np.ix_(p,p)] = M
                lookup = (subsets@orig@subsets.T)//divisors
                todo = np.flatnonzero(open_)
                for off in range(0,len(todo),512):
                    ids = todo[off:off+512]
                    r = masks[ids]
                    C = lookup[r[:,:,None],r[:,None,:]]
                    z = np.minimum(C,0)@d + np.maximum(C.diagonal(axis1=1,axis2=2),0)*d
                    open_[ids[np.all(z>=0,axis=1)]] = False
                assert not open_[idx]
                break
            if not open_[idx]:
                break
    left = int(open_.sum())*len(autos)
    print("sources",sources,"core edges",sorted(h.edges()),"automorphisms",len(autos),
          "whole aggregate-weight orders certified",factorial(n)-left,"/",factorial(n),
          "targeted orbits",attempted,"accepted Grams",accepted,flush=True)
    if left:
        diagnose(A,orders[np.flatnonzero(open_)[0]])
```
