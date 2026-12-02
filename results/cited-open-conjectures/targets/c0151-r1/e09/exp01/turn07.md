```python
import time
from collections import Counter
from functools import lru_cache

import networkx as nx
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Close the 15 unresolved supports, if possible. Unlike the preceding
# LPs, accept a non-strict coefficient certificate: the putative crossing
# is strict and every occupied coordinate is positive. Price the best of
# ALL four-partition quadratic certificates at each dual moment.
start = time.monotonic()
G = nx.from_graph6_bytes(br"KvZU\]t}a^Nf")
B0 = nx.to_numpy_array(G, dtype=np.int64)
masks = [1007,3563,3707,3902,3055,3567,3579,3711,3835,3903,3963,4075,3967,4079,4091]
assert max(map(len,nx.find_cliques(G))) == 4
stats = Counter()
closed, missed = [], []
examples = {}
rng = np.random.default_rng(907106)

@lru_cache(None)
def cutdata(l):
    sz = 1 << l
    bit = 1 << np.arange(l)
    X = ((np.arange(sz)[:,None] & bit) != 0).astype(float)
    ss, pp, offsets = [], [], []
    for s in range(sz):
        offsets.append(len(ss))
        p = s
        while True:
            ss.append(s)
            pp.append(p)
            if not p:
                break
            p = (p-1) & s
    return X, np.array(ss), np.array(pp), np.array(offsets)

def test(mask):
    l = mask.bit_count()
    S = [i for i in range(len(G)) if mask>>i & 1]
    B = B0[np.ix_(S,S)]
    I = np.eye(l,dtype=np.int64)
    ix = np.triu_indices(l)
    p = len(ix[0])
    H = 1-B
    X, ss, pp, offsets = cutdata(l)
    full = (1<<l)-1
    base = {}
    def store(bank,T,strict):
        row = np.ascontiguousarray(T[ix],dtype=np.int64)
        g = int(np.gcd.reduce(np.abs(row)))
        if not g:
            return
        row //= g
        key = row.tobytes()
        if key not in bank or strict:
            bank[key] = (row, strict)
    def partition(W):
        # The four parts may be empty. Decompose into two optimal bipartitions.
        M = W*(1+4*B)
        cost = np.einsum("si,ij,sj->s",X,M,X,optimize=False)
        val = cost[pp]+cost[ss^pp]
        pair = np.minimum.reduceat(val,offsets)
        s = int(np.argmin(pair+pair[::-1]))
        color = np.zeros(l,dtype=np.int64)
        for t,offset in ((s,0),(full^s,2)):
            z = offsets[t]
            u = int(pp[z+np.argmin(val[z:z+(1<<t.bit_count())])])
            for i in range(l):
                if t>>i & 1:
                    color[i] = offset + ((u>>i)&1)
        same = np.equal.outer(color,color)
        store(base,np.where(same,5*B,B-1),True)
    def gramcut(A,sign,W=None):
        a,U = np.linalg.eigh(A.astype(float))
        Y = (U*np.maximum(sign*a,0))@U.T
        Z = Y.copy()
        tau = 1.
        for _ in range(55 if W is not None else 0):
            C = Z-W*(Z-sign*A)/np.max(W)
            a,U = np.linalg.eigh(C)
            V = (U*np.maximum(a,0))@U.T
            nt = (1+np.sqrt(1+4*tau*tau))/2
            Z = V+(tau-1)/nt*(V-Y)
            tau,Y = nt,V
        a,U = np.linalg.eigh(Y)
        R = np.rint(32*U*np.sqrt(np.maximum(a,0))).astype(np.int64)
        A1 = 1024*A-sign*(R@R.T)
        assert np.max(abs(A1))<10**7
        store(base,16*A1*A1+1024**2*((12*B-9) if sign==1 else -9),True)
    store(base,16*B-9,True)
    for i in range(l):
        x = 1-I[i]
        store(base,8*(np.outer(x,B[i])+np.outer(B[i],x))-9,True)
    for sign,A in ((-1,B),(1,H)):
        gramcut(A,sign)
    for K in nx.find_cliques(nx.from_numpy_array(B)):
        if len(K)==4:
            N = B[:,K]
            Y = N@(4*np.eye(4,dtype=np.int64)-1)@N.T
            store(base,16*(4*B+Y)**2-144,True)
            N = H[:,K]
            store(base,12*B-9+16*(H-N@N.T)**2,True)
    for _ in range(16):
        w = rng.uniform(.15,1,l)
        partition(np.outer(w,w))
    lin = [*I]
    for a,b in [(0,1),(1,8),(1,4)]:
        for row in 16*(b-a)**2*B-9*b*(b-2*a)-9*b*b*I:
            lin.append(row//np.gcd.reduce(abs(row)))
    lin = np.array(lin)
    def certify(rows,extra):
        local = {}
        for j,u in enumerate(rows):
            for k,v in enumerate(rows[:j+1]):
                T = np.outer(u,v)+np.outer(v,u)
                # Omitted positive-entry products cannot improve a cut,
                # except that squares of occupied coordinates are useful
                # as explicit strictness witnesses.
                if (T<0).any() or (j==k and j<l):
                    store(local,T,j<len(lin) and k<len(lin))
        for rep in range(24):
            allrows = list(base.values()) + list(local.values())
            M = np.array([a for a,_ in allrows])
            strict = np.array([s for _,s in allrows])
            r = np.max(abs(M),axis=1)
            A = M/r[:,None]
            # Minimize the largest coefficient with unit total normalized
            # weight on strictly positive forms. Non-strict forms are free.
            eq = np.r_[strict.astype(float),0][None,:]
            res = linprog(np.r_[np.zeros(len(M)),1.],
                          A_ub=np.column_stack((A.T,-np.ones(p))),
                          b_ub=np.zeros(p),A_eq=eq,b_eq=[1.],
                          bounds=[(0,None)]*len(M)+[(-.05,None)],method="highs")
            assert res.success,res.message
            stats["LPs"]+=1
            if res.fun<=1e-8:
                # A nonnegative combination of these integer rows that
                # includes any strict row and is entrywise <=0 suffices.
                J = np.flatnonzero(res.x[:-1]>1e-9)
                def verify(v):
                    if min(v)<0 or not any(v[j]>0 and strict[i] for j,i in enumerate(J)):
                        return False
                    residual = v @ M[J].astype(object)
                    if max(residual)>0:
                        return False
                    stats["nonstrict residual"]+=int(max(residual)==0)
                    if "certificate" not in examples:
                        examples["certificate"] = dict(mask=mask,branches=extra,
                            rows=len(J),max_coefficient=str(max(residual)),
                            min_coefficient=str(min(residual)))
                    return True
                if len(J):
                    for d in (10**12,10**18):
                        v = np.array([round(d*res.x[i]/r[i]) for i in J],dtype=object)
                        if verify(v):
                            return True,None
                    # Reconstruct a ray on the exact active face. Only
                    # checked integer arithmetic can declare success.
                    residual = res.x[J]@A[J]
                    active = np.flatnonzero(abs(residual)<2e-8)
                    if len(J)<=85 and len(active)>=len(J)-1:
                        Z = A[J][:,active]
                        _,R,piv = qr(Z,mode="economic",pivoting=True)
                        rank = int(np.sum(np.abs(np.diag(R))>2e-9))
                        if rank==len(J)-1:
                            Z0 = M[J][:,active[piv[:rank]]].T
                            dm = DomainMatrix.from_Matrix(Matrix(Z0.tolist()))
                            basis = dm.nullspace().to_Matrix()
                            if basis.rows==1:
                                v = np.array([int(x) for x in basis],dtype=object)
                                if verify(v) or verify(-v):
                                    stats["reconstructed exact rays"]+=1
                                    return True,None
            mu = np.maximum(0,-res.ineqlin.marginals)
            if not mu.any():
                return False,None
            W = np.zeros((l,l))
            W[ix] = mu/mu.sum()/2
            W += W.T.copy()
            old=len(base)
            partition(W)
            a,U = np.linalg.eigh(W)
            for j in np.flatnonzero(a< -1e-8):
                v = np.rint(256*U[:,j]).astype(np.int64)
                store(base,np.outer(v,v),False)
            gramcut(B,-1,W)
            gramcut(H,1,W)
            if len(base)==old or rep==23:
                return False,W

    # Start with small homogeneous stationary cones. The maximum cell
    # exists even with ties, so validating all l branches is sufficient.
    todo=[([],0)]
    visited=0
    while todo and visited<110 and time.monotonic()-start<225:
        extra,depth=todo.pop()
        rows=np.vstack([lin]+[np.asarray(u)[None,:] for u in extra])
        ok,W=certify(rows,[u.tolist() for u in extra])
        visited+=1
        if ok:
            stats["exact leaves"]+=1
            continue
        if W is None or depth>=12:
            return False
        if not depth:
            for i in range(l):
                todo.append(([I[i]-I[j] for j in range(l) if i!=j],1))
            continue
        means=W.sum(axis=1)
        candidates=[]
        for i in range(l):
            for c in range(1,33):
                v=W[i]-c/64*means
                candidates.append((min(np.maximum(v,0).sum(),np.maximum(-v,0).sum()),i,c))
        merit,i,c=max(candidates)
        if merit<1e-10:
            return False
        v=64*I[i]-c
        todo.extend([(extra+[v],depth+1),(extra+[-v],depth+1)])
    return not todo

for m in masks:
    if time.monotonic()-start>225:
        break
    (closed if test(m) else missed).append(m)
    print("mask",m,"closed",m in closed,"elapsed",round(time.monotonic()-start,1),flush=True)
print("new exact exclusions",closed,"unresolved attempted",missed,
      "unattempted",sorted(set(masks)-set(closed)-set(missed)),
      "stats",dict(stats),"example",examples)
```
