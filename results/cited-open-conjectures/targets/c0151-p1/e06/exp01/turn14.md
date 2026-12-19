```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations, product
from math import gcd
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog

# A continuous alternative to box subdivision. Fit one local Gram per
# anchor triangle T and multiply its margin by w_T=prod_{i in T} w_i.
# A nonzero nonnegative mixture with nonnegative quintic margin proves
# the bound on the ENTIRE simplex (first for w>0, then by continuity).
# A certificate still works after ANY edge deletions, including in T.
ten = r"""I?LTMRo~w I?LT]^u}W I@R|uvi{W I@T|]ni{W I@UR|zeyW
I@U^F^u}_ I@UmfF|~_ I@UmfNx~_ I@UmfVt~_ I@UmfZr~_ I@Um~Zr~?
I@VdUf|~_ I@VfVe}vO I@Y]nfl}_ IB]leZRx_ IFHL]Zu}O IGL\mrrzo
IHUuS~k{_ IIe`}nj~? IKLT]Zr~? IKNJlnYyW""".split()
eleven = r"""J?Ca\fSyF~_ J?DlnRqvvz? J?LTMRp~n}? J@OZCMgsF~_
JACnNQ{{}}? JBI]P~gvnN? JGMMlz[^ff? JK?yt^M}^{? Ja`ljt{mly?""".split()
K, SCALE = 24, 144
rng = np.random.default_rng(140901)
start = time.monotonic()

def exact_ray(B,z,ngram):
    # The first ngram columns are actual Grams. The rest subtract
    # manifestly nonnegative AM-GM polynomials from the margin.
    ids = np.flatnonzero(z>1e-10)
    if not len(ids) or not np.any(ids<ngram):
        return None
    C = B[:,ids].toarray().astype(np.int64)
    u = z[ids]/max(z[ids])
    for den in (1,24,1440,1000000,1000000000):
        v = np.rint(den*u).astype(np.int64)
        if np.any(v[ids<ngram]) and np.all(C@v>=0):
            return ids,v
    if len(ids)>160:
        return None
    tight = np.flatnonzero(abs(C@u)<1e-5)
    if len(tight)<len(u)-1:
        return None
    _,_,p = qr(C[tight].T.astype(float),mode="economic",pivoting=True)
    N = sp.Matrix(C[tight[p[:len(u)-1]]].tolist()).to_DM().nullspace().to_Matrix()
    if N.rows!=1:
        return None
    v = [int(x) for x in N]
    if sum(v)<0:
        v = [-x for x in v]
    if min(v)<0:
        return None
    h = gcd(*v)
    v = np.array([x//h for x in v],dtype=object)
    if not any(v[ids<ngram]) or min(C.astype(object)@v)<0:
        return None
    return ids,v

def run(name):
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    n = len(g)
    autos = [tuple(f[i] for i in range(n)) for f in
             nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    tris = [T for T in combinations(range(n),3)
            if all(A[a,b] for a,b in combinations(T,2))]
    assert tris and max(map(len,nx.find_cliques(g)))==3
    # Orbit sums of coefficients certify the polynomial obtained by
    # averaging the Gram construction over all automorphisms.
    mask = lambda I: sum(1<<int(i) for i in I)
    rowid = {}
    count = 0
    for k in (4,5):
        for I in combinations(range(n),k):
            for r in (I if k==4 else (-1,)):
                if (mask(I),r) in rowid:
                    continue
                for f in autos:
                    rowid[mask(f[i] for i in I),f[r] if r>=0 else -1] = count
                count += 1
    row, col, val = [],[],[]
    seen = set()
    meta = []
    def add(idx,values,info):
        ix = np.asarray(idx,dtype=int)
        v = np.asarray(values,dtype=np.int64)
        key = tuple((int(i),int(x)) for i,x in zip(ix,v) if x)
        if key in seen:
            return
        seen.add(key)
        j = len(meta)
        meta.append(info)
        for i,x in key:
            row.append(i)
            col.append(j)
            val.append(x)
    simplex = K*np.eye(3,dtype=np.int64)-K//3
    for T in tris:
        if T!=min(tuple(sorted(f[i] for i in T)) for f in autos):
            continue
        O = [i for i in range(n) if i not in T]
        allowed = [np.flatnonzero(A[i,list(T)]==0).tolist() for i in O]
        assignments = np.array(list(product(*allowed)),dtype=int)
        if len(assignments)>1300:
            assignments = assignments[rng.choice(len(assignments),1300,replace=False)]
        proposals = [simplex[c] for c in assignments]
        for rep in range(165):
            Z = []
            for allow in allowed:
                if rep==0:
                    v = simplex[allow].mean(axis=0)
                elif len(allow)==2 and rng.random()<.38:
                    t = (set(range(3))-set(allow)).pop()
                    v = -simplex[t]*rng.choice([.5,.75,1.])
                elif rng.random()<.45:
                    v = simplex[rng.choice(allow)]
                else:
                    v = simplex[allow].mean(axis=0)
                Z.append(v)
            proposals.append(np.rint(Z).astype(np.int64))
        V = np.array(proposals)
        X = np.empty((len(V),n,3),dtype=np.int64)
        X[:,list(T)] = simplex
        X[:,O] = V
        H = X@X.transpose(0,2,1)
        M = (SCALE*(4*K**4-9*np.maximum(H**2,(A*K*K+H)**2)))//K**4
        assert np.min(M[:,list(T),:])>=0
        assert np.all(M[:,list(T),:][:,:,list(T)]==0)
        small = {}
        def term(key,x):
            j = rowid[key]
            small[j] = small.get(j,0)+x
        for a,b in combinations(O,2):
            term((mask(T+(a,b)),-1),2*M[:,a,b])
        for a in O:
            s = mask(T+(a,))
            term((s,a),M[:,a,a])
            for t in T:
                term((s,t),2*M[:,a,t])
        idx = sorted(small)
        cols = np.array([small[j] for j in idx]).T
        _,which = np.unique(cols,axis=0,return_index=True)
        for q in which:
            add(idx,cols[q],(T,tuple(map(tuple,V[q].tolist()))))
    ng = len(meta)
    # For five distinct cells S and i,j in S, the difference
    # w_{S\{j}}w_i + w_{S\{i}}w_j - 2w_S is nonnegative, even at
    # zero weights. Each such identity is an optional rational column.
    for I in combinations(range(n),5):
        s = mask(I)
        for i,j in combinations(I,2):
            a = rowid[s^(1<<j),i]
            b = rowid[s^(1<<i),j]
            c = rowid[s,-1]
            z = Counter({c:2*SCALE})
            z[a] -= SCALE
            z[b] -= SCALE
            ix = sorted(z)
            add(ix,[z[v] for v in ix],None)
    B = sparse.csc_matrix((np.array(val,dtype=np.int64),(row,col)),
                          shape=(count,len(meta)))
    for stop in (ng,len(meta)):
        C = B[:,:stop]
        # An integer sign check on the reconstructed ray, not HiGHS'
        # status, establishes feasibility.
        loss = np.r_[np.ones(ng),np.full(stop-ng,.02)]
        res = linprog(loss,A_ub=-C.astype(float)/SCALE,b_ub=np.zeros(count),
                      A_eq=sparse.csr_matrix(np.r_[np.ones(ng),np.zeros(stop-ng)][None,:]),
                      b_eq=[1.],bounds=(0,None),method="highs",
                      options={"time_limit":5.})
        if not res.success:
            continue
        ray = exact_ray(C,res.x,ng)
        if ray is not None:
            ix,v = ray
            used = [(meta[j],int(t)) for j,t in zip(ix,v) if j<ng and t]
            print(name,"WHOLE SIMPLEX","triangle Grams",len(used),
                  "AM-GM columns",sum(int(j>=ng and bool(t)) for j,t in zip(ix,v)),
                  "coefficient orbits",count,"Gram bank",ng,
                  "first (triangle, remaining factor rows in vertex order, multiplier)",
                  used[0],flush=True)
            return True
    print(name,"not closed by quintic ansatz","coefficient orbits",count,
          "Gram bank",ng,"LP status",res.status,flush=True)
    return False

for names in (ten,eleven):
    closed = []
    tested = 0
    for name in names:
        if time.monotonic()-start>252:
            break
        tested += 1
        if run(name):
            closed.append(name)
    print("order",len(names[0])-0 if False else ord(names[0][0])-63,
          "whole-simplex certificates",len(closed),"/",tested,"closed",closed,flush=True)
```
