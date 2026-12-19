```python
import time
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# At a violating maximum P=s+(C), p_i=(C_+^2)_ii=P*w_i and
# d_i=(Bw)_i. With rho<=sqrt(P), (C_+)_ii >= p_i/sqrt(P)
# and the positive spectral projector has diagonal >= p_i/P=w_i.
# C has zero diagonal, so (C_-)_ii=(C_+)_ii. Cauchy-Schwarz on
# the negative eigenspace gives (C_-^2)_ii >= P*w_i^2/(1-w_i).
# Thus (1-w_i)*d_i >= P > 9/16 on EVERY occupied cell.
# Test these necessary conditions and exact quadratic certificates.
start = time.monotonic()
G = nx.from_graph6_bytes(br"KvZU\]t}a^Nf")
B0 = nx.to_numpy_array(G, dtype=np.int64)
h = len(G)
assert max(map(len,nx.find_cliques(G))) == 4
tri = [sum(1<<i for i in q) for q in combinations(range(h),3)
       if all(B0[i,j] for i,j in combinations(q,2))]
tf = [all(m&q != q for q in tri) for m in range(1<<h)]

def hard(m):
    s = m
    while s:
        if tf[s] and tf[m^s]:
            return False
        s = (s-1)&m
    return True

supports = sorted((m for m in range(1,1<<h) if hard(m)),
                  key=lambda m:(m.bit_count(),m))
stats = Counter()
misses = []
examples = {}
def test(mask):
    S = [i for i in range(h) if mask>>i & 1]
    B = B0[np.ix_(S,S)]
    l = len(S)
    I = np.eye(l,dtype=np.int64)
    one = np.ones(l,dtype=np.int64)
    ix = np.triu_indices(l)
    p = len(ix[0])
    # Tangents to 9/(16*(1-x)) at x=a/b; rows are integer,
    # nonnegative on any violating stationary support.
    lin = [*I]
    for a,b in [(0,1),(1,8),(1,4)]:
        M = 16*(b-a)**2*B - 9*b*(b-2*a) - 9*b*b*I
        for row in M:
            lin.append(row//np.gcd.reduce(abs(row)))
    lin = np.array(lin)
    def normrows(A):
        return np.maximum(1,np.max(np.abs(A),axis=1))
    def empty(rows):
        r = normrows(rows)
        A = rows/r[:,None]
        s = linprog(np.r_[np.zeros(len(A)),1.], A_ub=np.column_stack((A.T,-np.ones(l))),
                    b_ub=np.zeros(l), A_eq=[np.r_[np.ones(len(A)),0]], b_eq=[1.],
                    bounds=[(0,None)]*len(A)+[(None,None)],method="highs")
        assert s.success, s.message
        if s.fun >= -1e-8:
            return False
        v = np.rint(10**10*np.maximum(s.x[:-1],0)/r).astype(np.int64)
        residual = v.astype(object) @ rows.astype(object)
        if max(residual) < 0:
            stats["exact linear exclusions"] += 1
            if "linear" not in examples:
                examples["linear"]=(mask,[(i,int(x)) for i,x in enumerate(v) if x],
                                    list(residual))
            return True
        return False

    if empty(lin):
        return True
    negrows = []
    posrows = []
    negkeys, poskeys = set(),set()
    def put(T, positive):
        row = T[ix].copy()
        gcd = np.gcd.reduce(abs(row))
        if gcd == 0:
            return False
        row //= gcd
        keys = poskeys if positive else negkeys
        if row.tobytes() in keys:
            return False
        keys.add(row.tobytes())
        (posrows if positive else negrows).append(row)
        return True
    # All negrows are positive multiples of universal upper forms for
    # the SIGN of 16P-9 (with homogeneous mass normalization). Posrows
    # represent nonnegative forms on the necessary stationary cone.
    put(16*B-9,False)
    for i in range(l):
        x = one-I[i]
        put(8*(np.outer(x,B[i])+np.outer(B[i],x))-9,True)
    H = 1-B
    def spectral_form(A, sign, W):
        a,U = np.linalg.eigh(A.astype(float))
        Y = (U*np.maximum(sign*a,0))@U.T
        Z = Y.copy()
        tau = 1.
        for _ in range(65 if W is not None else 0):
            C = Z - W*(Z-sign*A)/np.max(W)
            a,U = np.linalg.eigh(C)
            V = (U*np.maximum(a,0))@U.T
            nt = (1+np.sqrt(1+4*tau*tau))/2
            Z = V+(tau-1)/nt*(V-Y)
            tau,Y = nt,V
        a,U = np.linalg.eigh(Y)
        R = np.rint(64*U*np.sqrt(np.maximum(a,0))).astype(np.int64)
        D = 64**2
        residual = D*A - sign*(R@R.T)
        assert np.max(abs(residual)) < 10**8
        T = 16*residual**2 + D*D*((12*B-9) if sign==1 else -9)
        return put(T,False)
    spectral_form(B,-1,None)
    spectral_form(H,1,None)
    for K in nx.find_cliques(nx.from_numpy_array(B)):
        if len(K)==4:
            N = B[:,K]
            Y = N@(4*np.eye(4,dtype=np.int64)-1)@N.T
            put(16*(4*B+Y)**2-144,False)
            N = H[:,K]
            put(12*B-9 + 16*(H-N@N.T)**2,False)
    def solve(rows):
        a,b = np.triu_indices(len(rows))
        P = rows[a[:,None],ix[0]]*rows[b[:,None],ix[1]]
        P += rows[b[:,None],ix[0]]*rows[a[:,None],ix[1]]
        P = np.unique(P[np.any(P<0,axis=1)],axis=0)
        for rep in range(18):
            M = np.vstack((negrows,posrows,P))
            r = normrows(M)
            A = M/r[:,None]
            k = len(negrows)
            eq = np.r_[np.ones(k),np.zeros(len(A)-k+1)]
            res = linprog(np.r_[np.zeros(len(A)),1.],
                          A_ub=np.column_stack((A.T,-np.ones(p))), b_ub=np.zeros(p),
                          A_eq=[eq], b_eq=[1.],
                          bounds=[(0,None)]*len(A)+[(-.1,None)],method="highs")
            assert res.success,res.message
            stats["quadratic LPs"] += 1
            if res.fun < -1e-9:
                # Quantize coefficients BEFORE row normalization, then
                # combine Fraction coefficients to retain small Gram cuts.
                v = np.rint(10**10*np.maximum(res.x[:-1],0)).astype(np.int64)
                if v[:k].any():
                    out = np.zeros(p,dtype=object)
                    for i in np.flatnonzero(v):
                        out += F(int(v[i]),int(r[i]))*M[i].astype(object)
                    if max(out) <= 0:
                        stats["exact quadratic leaves"] += 1
                        return True,None
            mu = np.maximum(0,-res.ineqlin.marginals)
            if not mu.any():
                return False,None
            W = np.zeros((l,l))
            W[ix] = mu/mu.sum()/2
            W += W.T.copy()
            old = len(posrows)+len(negrows)
            a,V = np.linalg.eigh(W)
            for j in np.flatnonzero(a < -1e-7):
                v = np.rint(1024*V[:,j]).astype(np.int64)
                put(np.outer(v,v),True)
            spectral_form(B,-1,W)
            spectral_form(H,1,W)
            if len(posrows)+len(negrows)==old or rep==17:
                return False,W

    todo = [(lin,0)]
    visited=0
    while todo and visited<125 and time.monotonic()-start<222:
        rows,depth=todo.pop()
        visited+=1
        if depth and empty(rows):
            continue
        ok,W=solve(rows)
        if ok:
            stats["greatest depth"]=max(stats["greatest depth"],depth)
            continue
        if W is None or depth>=14:
            return False
        means=W.sum(axis=1)
        best=(-1,None)
        for i in range(l):
            for c in range(1,33):
                v=W[i]-(c/64)*means
                score=min(np.maximum(v,0).sum(),np.maximum(-v,0).sum())
                if score>best[0]:
                    best=score,64*I[i]-c
        if best[0]<1e-10:
            return False
        g=best[1]
        todo += [(np.vstack((rows,g)),depth+1),(np.vstack((rows,-g)),depth+1)]
    return not todo

for m in supports:
    if time.monotonic()-start >= 222:
        break
    if test(m):
        stats["proved size "+str(m.bit_count())]+=1
    else:
        misses.append(m)
    stats["attempts"]+=1
print("core",repr(nx.to_graph6_bytes(G,header=False).strip()),"hard",len(supports),
      "counts",dict(stats),"unresolved",misses,
      "unattempted",len(supports)-stats["attempts"],"certificate example",examples,
      "seconds",round(time.monotonic()-start,1))
```
