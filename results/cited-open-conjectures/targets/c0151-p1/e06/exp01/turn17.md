```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog
from scipy.linalg import qr

names = r"""I?LT]^u}W I@R|uvi{W I@T|]ni{W I@UR|zeyW I@UmfF|~_
I@UmfNx~_ I@UmfVt~_ I@UmfZr~_ I@Um~Zr~? I@VdUf|~_ I@VfVe}vO
I@Y]nfl}_ IGL\mrrzo IIe`}nj~? IKNJlnYyW""".split()
K = 90
SCALE = K*K
rng = np.random.default_rng(173091)

def run(name, budget):
    start = time.monotonic()
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(g)
    i,j = np.triu_indices(n)
    m = len(i)
    mult = 1+(i!=j).astype(np.int64)
    E = np.eye(n,dtype=np.int64)
    allv = (1<<n)-1
    sets = ((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    adj = [sum(1<<v for v in g[k]) for k in range(n)]
    def bits(x):
        while x:
            t = x&-x
            yield t.bit_length()-1
            x ^= t
    omega = [0]*(1<<n)
    ind = [False]*(1<<n)
    ind[0] = True
    for s in range(1,1<<n):
        u = (s&-s).bit_length()-1
        omega[s] = max(omega[s^(1<<u)],1+omega[s&adj[u]])
        ind[s] = omega[s]==1
    assert omega[-1]==3
    @lru_cache(None)
    def chi(s):
        if not s:
            return 0
        if ind[s]:
            return 1
        u = s&-s
        t = s
        best = s.bit_count()
        while t:
            if t&u and ind[t]:
                best = min(best,1+chi(s^t))
                if best==omega[s]:
                    break
            t = (t-1)&s
        return best
    def prod(a,b):
        return a[...,i]*b[...,j]+(i!=j)*a[...,j]*b[...,i]
    F, G = [], []
    fseen,gseen = set(),set()
    def append(bank,seen,f):
        f = np.asarray(f,dtype=np.int64)
        d = np.gcd.reduce(abs(f))
        if not d:
            return
        f = f//d
        k = f.tobytes()
        if k not in seen:
            bank.append(f)
            seen.add(k)
    def sufficient(f):
        append(F,fseen,f)
    def constraint(f):
        if np.min(f)<0:
            append(G,gseen,f)
    def gram(Z):
        H = Z@Z.T
        assert np.max(abs(H))<=4*K*K
        M = 4*K**4-9*np.maximum(H**2,(A*K*K+H)**2)
        sufficient(mult*((M[i,j]*SCALE)//K**4))
    def spectral(w):
        a = np.sqrt(np.maximum(w,.0000001))
        lam,V = np.linalg.eigh(a[:,None]*A*a)
        Z = V*np.sqrt(np.maximum(-lam,0))/a[:,None]
        Z /= np.maximum(1,np.linalg.norm(Z,axis=1)/1.8)[:,None]
        gram(np.rint(K*Z).astype(np.int64))

    # Additional necessary conditions on a strict counterexample.
    # For every proper bipartition S,T the induction through nine cells
    # bounds the block positive norms by a=q_S |S|, b=q_T |T|.
    # The 2x2 block comparison has cross entry sqrt(e_cross). If it has
    # two positive eigenvalues their squared sum <= (a+b)^2 <= Q^2.
    # Otherwise its sole positive eigenvalue is <=Q if the determinant
    # (Q-a)(Q-b)-e_cross is nonnegative, Q=2n/3.
    # Separately, pinching the negative-part witness onto the two blocks
    # gives s^- >= 2 m(S)/chi(S) + 2 m(T)/chi(T). Both sufficient
    # polynomials below remain valid after arbitrary individual deletions.
    for s in range(1,1<<(n-1)):
        t = allv^s
        b,c = sets[s],sets[t]
        qs,qt = (6-6//omega[s]),(6-6//omega[t])
        cross = ((b[i]!=b[j]) & (A[i,j]!=0)).astype(np.int64)
        sufficient(prod(4-qs*b,4-qt*c)-36*cross)
        cs,ct = chi(s),chi(t)
        # 9*cs*ct times the squared margin lower bound.
        sufficient(4*cs*ct*mult-18*A[i,j]*(cs*ct-ct*b[i]*b[j]-cs*c[i]*c[j]))
    c = chi(allv)
    sufficient(4*c*mult-18*(c-1)*A[i,j])
    structural = len(F)
    baseL = np.vstack([E,9*A-4])
    a,b = np.triu_indices(len(baseL))
    for f in prod(baseL[a],baseL[b]):
        constraint(f)
    spectral(np.ones(n))
    for _ in range(45):
        spectral(np.exp(rng.uniform(-2.5,2,n)))
    simp = K*np.eye(3,dtype=np.int64)-K//3
    for s in range(1,allv):
        if omega[s]!=3:
            continue
        I = list(bits(s))
        B = A[np.ix_(I,I)]
        _,cl = np.unique(B,axis=0,return_inverse=True)
        if max(cl)!=2 or not np.array_equal(B,cl[:,None]!=cl):
            continue
        O = list(bits(allv^s))
        for mode in range(5):
            Z = np.empty((n,3),dtype=np.int64)
            Z[I] = simp[cl]
            for v in O:
                f = np.array([A[v,np.asarray(I)[cl==k]].mean() for k in range(3)])
                free = np.flatnonzero(f==0)
                Z[v] = np.rint(simp[free].mean(axis=0) if mode==0 else
                               -(f@simp)*(.5 if mode==1 else 1.) if mode<=2
                               else simp[rng.choice(free)])
            gram(Z)
    def norm(B):
        return np.maximum(1,abs(B).max(axis=1))
    stats = Counter()
    def exact(B,u,nf):
        ids = np.flatnonzero(u>1e-10)
        C = B[ids]
        if not np.any(ids<nf):
            return False
        v = u[ids]/max(u[ids])
        for den in (1,18,1800,10000000):
            z = np.rint(den*v).astype(np.int64)
            if np.any(z[ids<nf]) and np.all(z@C>=0):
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
        if min(z)<0 or not any(t for t,k in zip(z,ids) if k<nf):
            return False
        return min(np.array(z,dtype=object)@C.astype(object))>=0
    stack = [((),(),())]
    unresolved = []
    last = None
    while stack and time.monotonic()-start<budget:
        path,warmf,warmg = stack.pop()
        L = np.concatenate([baseL,np.array(path,dtype=np.int64).reshape(-1,n)])
        a,b = np.triu_indices(len(L))
        extra = prod(L[a],L[b])
        extra = extra[(b>=len(baseL))&(extra.min(axis=1)<0)]
        # Keep global indices stable when adding new cuts to either bank.
        local = [z for z in extra]
        def allg():
            return np.array(local+G,dtype=np.int64)
        Wg = allg()
        Wf = np.array(F)
        nf,ng = norm(Wf),norm(Wg)
        ids = set(warmf) or {structural}
        gs = {len(local)+k for k in warmg}
        closed = False
        stats["nodes"] += 1
        w = None
        for it in range(100):
            fi,gi = sorted(ids),sorted(gs)
            B = np.vstack([Wf[fi],-Wg[gi]])
            h = norm(B)
            lp = np.column_stack((B/h[:,None],-np.r_[np.ones(len(fi)),np.zeros(len(gi))]))
            res = linprog(np.r_[np.zeros(m),1.],A_ub=lp,b_ub=np.zeros(len(B)),
                          A_eq=np.r_[mult,0.][None,:],b_eq=[1.],
                          bounds=[(0,None)]*m+[(None,None)],method="highs")
            stats["LPs"] += 1
            if not res.success:
                break
            if res.fun>=-1e-9 and exact(B,-res.ineqlin.marginals/h,len(fi)):
                closed = True
                stats["closed"] += 1
                break
            x = np.maximum(0,res.x[:m])
            X = np.zeros((n,n))
            X[i,j] = X[j,i] = x
            w = X.sum(axis=1)
            last = w
            # Add several independent violated conditions in one pass.
            inc = False
            sf = (Wf@x)/nf
            sg = -(Wg@x)/ng
            for k in np.argpartition(sf,-4)[-4:]:
                if sf[k]>res.fun+1e-8 and int(k) not in ids:
                    ids.add(int(k))
                    inc = True
            for k in np.argpartition(sg,-5)[-5:]:
                if sg[k]>1e-8 and int(k) not in gs:
                    gs.add(int(k))
                    inc = True
            if inc:
                continue
            lam,V = np.linalg.eigh(X)
            for k in np.flatnonzero(lam<-.00001)[:4]:
                v = np.rint(36*V[:,k]/max(abs(V[:,k]))).astype(np.int64)
                cut = prod(v,v)
                if cut@x<-.001:
                    old = len(G)
                    constraint(cut)
                    if len(G)>old:
                        gs.add(len(local)+old)
                        inc = True
            if inc:
                Wg = allg()
                ng = norm(Wg)
                continue
            old = len(F)
            spectral(w)
            if len(F)>old:
                Wf = np.array(F)
                nf = norm(Wf)
                if Wf[-1]@x/nf[-1]>res.fun+1e-8:
                    ids.add(old)
                    continue
            break
        if closed:
            continue
        if w is None or len(path)>=18:
            unresolved.append(path)
            continue
        hotf,hotg = (),()
        if res.success:
            mu = -res.ineqlin.marginals
            hotf = tuple(fi[k] for k in np.flatnonzero(mu[:len(fi)]>1e-8))
            hotg = tuple(gi[k]-len(local) for k in np.flatnonzero(mu[len(fi):]>1e-8)
                         if gi[k]>=len(local))
        cov = X-np.outer(w,w)
        cand = list(E)+[E[a]-E[b] for a,b in combinations(range(n),2)]
        choices = []
        for v in cand:
            for den in (18,37):
                r = den*v-int(np.rint(den*(v@w)))
                r = tuple(map(int,r//gcd(*map(int,r))))
                if r not in path and tuple(-z for z in r) not in path:
                    choices.append(((v@cov@v)/(v@v)*(1 if den==18 else .95),r))
        if not choices:
            unresolved.append(path)
            continue
        r = max(choices)[1]
        stack.extend([(path+(r,),hotf,hotg),(path+(tuple(-z for z in r),),hotf,hotg)])
    ok = not stack and not unresolved
    print(name,"WHOLE" if ok else "open","structural rows",structural,
          "frontier",len(stack),"failed",len(unresolved),dict(stats),flush=True)
    if not ok and last is not None:
        w = np.maximum(1,np.rint(3000*last)).astype(np.int64)
        N = int(w.sum())
        d = np.sqrt(w/N)
        lam,V = np.linalg.eigh(d[:,None]*A*d)
        def witness(sign):
            Z = np.rint(1500*V*np.sqrt(np.maximum(sign*lam,0))/d[:,None]).astype(np.int64)
            return (Z@Z.T).astype(object)
        W = np.outer(w,w).astype(object)
        H = witness(1)
        L,H2 = int((W*A*H).sum()),int((W*H**2).sum())
        low = Fraction(L**2,N*N*H2) if L>0 else Fraction(0)
        up = Fraction(int((W*(1500**2*A+witness(-1))**2).sum()),N*N*1500**4)
        print("  unresolved proposal",w.tolist(),"exact normalized interval",low,up,flush=True)
        if low>Fraction(4,9):
            print("  CROSSING",name,"omega=3","integer Gram",H.tolist(),"L,H2",L,H2,flush=True)
    return ok

closed = [name for name in names if run(name,15)]
print("10-cell whole-simplex coverage including six prior cores",6+len(closed),"/ 21",
      "newly closed",closed,flush=True)
```
