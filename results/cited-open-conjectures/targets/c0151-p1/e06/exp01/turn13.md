```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from functools import lru_cache
from collections import Counter
from itertools import combinations
from math import gcd
import numpy as np
import networkx as nx
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

# Work in off-diagonal pair masses x_ij=w_i*w_j. A Gram of diagonal
# 2/3 has ZERO diagonal margin, so its entire certificate is linear in
# x. Split on b*w_i >= a*w_j: this gives n-2 simultaneous exact
# inequalities b*x_ik >= a*x_jk. A Farkas certificate can close a
# whole cone without enumerating any corners, weight orders, or cliques.
names = r"""I?LTMRo~w I?LT]^u}W I@R|uvi{W I@T|]ni{W I@UR|zeyW
I@U^F^u}_ I@UmfF|~_ I@UmfNx~_ I@UmfVt~_ I@UmfZr~_ I@Um~Zr~?
I@VdUf|~_ I@VfVe}vO I@Y]nfl}_ IB]leZRx_ IFHL]Zu}O IGL\mrrzo
IHUuS~k{_ IIe`}nj~? IKLT]Zr~? IKNJlnYyW""".split()
K = 60
S = K*K
rng = np.random.default_rng(133726)

@lru_cache(None)
def color_table(n):
    cc = [()]
    for i in range(n):
        cc = [c+(j,) for c in cc for j in range(min(3,max(c,default=-1)+2))]
    c = np.array(cc)
    ii,jj = np.triu_indices(n,1)
    return (c[:,ii]==c[:,jj]).astype(np.int32)

def certified_dual(F,G,res,stats):
    # F rows are in units of S; G rows specify G*x >= 0.
    # Prove sum pF - sum cG >= 0, p,c>=0, some p>0.
    mult = -res.ineqlin.marginals
    p = np.flatnonzero(mult[:len(F)]>1e-10)
    c = np.flatnonzero(mult[len(F):]>1e-10)
    if not len(p):
        return False
    B = np.vstack([F[p],-S*G[c]]).astype(np.int64)
    u = np.r_[mult[p],mult[len(F)+c]]
    for den in (10000,10000000):
        z = np.rint(den*u).astype(np.int64)
        if z.max(initial=0)<10**9 and z[:len(p)].sum()>0 and np.all(z@B>=0):
            stats["rounded Farkas"] += 1
            return True
    # Reconstruct the supporting face exactly. The float solution only
    # selects rows/columns; a proposed integer null vector must satisfy
    # EVERY sign condition, not just the equations used to construct it.
    if len(u)>48:
        return False
    tight = np.flatnonzero(abs(u@B)<.00001)
    if len(tight)<len(u)-1:
        return False
    if len(u)==1:
        return np.min(B[0])>=0
    _,_,piv = qr(B[:,tight].astype(float),mode="economic",pivoting=True)
    T = B[:,tight[piv[:len(u)-1]]].T
    ns = sp.Matrix(T.tolist()).to_DM().nullspace().to_Matrix()
    if ns.rows!=1:
        return False
    z = [int(x) for x in ns]
    if sum(z)<0:
        z = [-x for x in z]
    if min(z)<0 or not any(z[:len(p)]):
        return False
    div = gcd(*z)
    z = np.array([x//div for x in z],dtype=object)
    if np.min(z@B.astype(object))<0:
        return False
    stats["exact null-vector Farkas"] += 1
    return True

def run(name,seconds):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(A)
    ii,jj = np.triu_indices(n,1)
    m = len(ii)
    e = A[ii,jj]
    idx = np.zeros((n,n),dtype=int)
    idx[ii,jj] = idx[jj,ii] = np.arange(m)
    P = color_table(n)
    defect = P@e
    V = P[defect<=defect.min()+4].astype(float)
    VF = V.astype(np.int64)
    base = K*(3*e-1)
    fs = []
    known = set()
    def add(f):
        f = np.asarray(f,dtype=np.int64)
        key = f.tobytes()
        if key not in known:
            known.add(key)
            fs.append(f)
            return True
        return False
    def fit(x):
        j = int(np.argmin(V@(x*(1+6*e))))
        q = V[j].copy()
        mix = np.zeros(len(V))
        mix[j] = 1
        for _ in range(38):
            grad = x*(e-1/3+q)
            j = int(np.argmin(V@grad))
            u = V[j]-q
            den = (u*u)@x
            a = np.clip(-(u@grad)/den,0,1) if den>1e-16 else 0
            if a<1e-8:
                break
            q += a*u
            mix *= 1-a
            mix[j] += a
        raw = K*mix
        c = np.floor(raw).astype(np.int64)
        left = K-int(c.sum())
        if left:
            c[np.argsort(c-raw)[:left]] += 1
        assert np.min(c)>=0 and c.sum()==K
        return 4*S-(base+3*(c@VF))**2
    for v in P[defect<=defect.min()+1]:
        add(4*S-(base+3*K*v)**2)
    for rep in range(80):
        w = np.exp(rng.uniform(-3,2,n))
        add(fit(w[ii]*w[jj]))
    # Add signed Grams exact on every induced tripartite support.
    simp = np.eye(3)-np.ones((3,3))/3
    for mask in range(1,1<<n):
        I = np.flatnonzero((mask>>np.arange(n))&1)
        a = A[np.ix_(I,I)]
        _,c = np.unique(a,axis=0,return_inverse=True)
        if c.max()!=2 or not np.array_equal(a,c[:,None]!=c):
            continue
        O = np.flatnonzero(~np.isin(np.arange(n),I))
        for mode in range(4):
            X = np.empty((n,3))
            X[I] = simp[c]
            for i in O:
                f = np.array([A[i,I[c==j]].mean() for j in range(3)])
                X[i] = (simp[f==0].mean(axis=0) if mode==0 else
                        -(f@simp)*[0,.5,.75,1][mode])
            Z = np.rint(K*X).astype(np.int64)
            if np.any((Z*Z).sum(axis=1)>2*S//3):
                continue
            H = (Z@Z.T)[ii,jj]
            add((4*S*S-9*np.maximum(H**2,(S*e+H)**2))//S)
    init = len(fs)
    pool = np.array(fs)
    stats = Counter()
    ratios = [(1,1),(1,2),(2,1),(1,4),(4,1),(1,8),(8,1),
              (2,3),(3,2),(3,4),(4,3)]
    groups = []
    tests = []
    divs = []
    for i,j in zip(ii,jj):
        other = [k for k in range(n) if k not in (i,j)]
        l,r = idx[i,other],idx[j,other]
        for a,b in ratios:
            B = np.zeros((n-2,m),dtype=np.int64)
            B[np.arange(n-2),l] = b
            B[np.arange(n-2),r] = -a
            groups.append(B)
            tests.append((int(i),int(j),a,b))
            divs.append(max(a,b))
    groups = np.array(groups)
    lhs = np.array([np.argmax(B,axis=1) for B in groups])
    rhs = np.array([np.argmin(B,axis=1) for B in groups])
    ca = np.array([b for i,j,a,b in tests])[:,None]
    cb = np.array([a for i,j,a,b in tests])[:,None]
    divs = np.array(divs)
    eq = np.r_[np.ones(m),0.][None,:]
    objective = np.r_[np.zeros(m),1.]
    start = time.monotonic()
    stack = [((),())]
    unresolved = []
    deepest = 0
    while stack and time.monotonic()-start<seconds:
        path,warm = stack.pop()
        stats["nodes"] += 1
        deepest = max(deepest,len(path))
        G = (np.vstack([sign*groups[j] for j,sign in path])
             if path else np.zeros((0,m),dtype=np.int64))
        ids = list(warm) or [0]
        closed = False
        for _ in range(45):
            F = pool[ids]
            H = np.vstack((np.column_stack((F/S,-np.ones(len(F)))),
                           np.column_stack((-G,np.zeros(len(G))))))
            res = linprog(objective,A_ub=H,b_ub=np.zeros(len(H)),A_eq=eq,b_eq=[1.],
                          bounds=[(0,None)]*m+[(None,None)],method="highs")
            stats["LPs"] += 1
            if not res.success:
                break
            x = np.maximum(0,res.x[:m])
            if res.fun>=-1e-8:
                if certified_dual(F,G,res,stats):
                    closed = True
                    break
            z = pool@x
            j = int(np.argmax(z))
            if z[j]<-.000001 and res.fun<0:
                f = fit(x)
                if f@x>z[j]+.00001 and add(f):
                    pool = np.vstack((pool,f))
                    j = len(pool)-1
                    z = np.r_[z,f@x]
            if j in ids or z[j]/S<=res.fun+1e-8:
                break
            ids.append(j)
        if closed:
            stats["closed cones"] += 1
            continue
        if not res.success or len(path)>=32:
            unresolved.append(path)
            continue
        # A true product vector cannot have both signs within one
        # comparison group. Pick a false product consistency relation
        # whose two children BOTH exclude the current relaxed optimizer.
        d = (ca*x[lhs]-cb*x[rhs])/divs[:,None]
        score = np.minimum(d.max(axis=1),-d.min(axis=1))
        for j,sgn in path:
            score[j] = -1
        j = int(np.argmax(score))
        if score[j]<1e-9:
            unresolved.append(path)
            continue
        hot = tuple(ids[k] for k in np.flatnonzero(
            -res.ineqlin.marginals[:len(F)]>1e-9))
        stack.extend([(path+((j,-1),),hot),(path+((j,1),),hot)])
    print(name,"initial/final Grams",init,len(pool),"whole simplex",not(stack or unresolved),
          "open frontier",len(stack),"unsplit failures",len(unresolved),
          "max depth",deepest,dict(stats),flush=True)

for name in names:
    run(name,9)
```
