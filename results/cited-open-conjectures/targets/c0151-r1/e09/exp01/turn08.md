```python
import time
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# Try to exclude the remaining stationary supports, not just individual
# blow-ups. For C=sqrt(W) B sqrt(W), r_i=sqrt(W) B[:,i], and positive
# spectral projector E, stationarity gives s+(C)=r_i' E r_i on support.
# For c=3/4, a>0, b=(2a+c)/(a+c)^2, p(x)=(1+x/a)^2(1-b*x)
# majorizes 1_{x>0} on (-infinity,c]: on [0,c] it is log-concave
# with endpoint values 1. Hence r_i' p(C) r_i > 9/16 is necessary.
# At a=1/4 this polynomial annihilates the negative balanced-K4 mode.
start = time.monotonic()
G = nx.from_graph6_bytes(br"KvZU\]t}a^Nf")
assert max(map(len, nx.find_cliques(G))) == 4
masks = [1007,3563,3707,3902,3055,3567,3579,3711,3835,3903,3963,4075,3967,4079,4091]
graphs = {m: G.subgraph([i for i in G if m>>i&1]).copy() for m in masks}
classes = []
for m in masks:
    for group in classes:
        if nx.is_isomorphic(graphs[m], graphs[group[0]]):
            group.append(m)
            break
    else:
        classes.append([m])
print("isomorphic stationary supports", classes, flush=True)
stats = Counter()

def test(m, seconds):
    stop = time.monotonic()+seconds
    S = sorted(graphs[m])
    B = nx.to_numpy_array(graphs[m], nodelist=S, dtype=np.int64)
    l = len(B)
    I = np.eye(l,dtype=np.int64)
    H = 1-B
    bits = 5**np.arange(l,dtype=np.int64)
    u,v,j,k = np.indices((l,)*4)
    code, inv, multiplicity = np.unique(
        (bits[u]+bits[v]+bits[j]+bits[k]).ravel(),
        return_inverse=True,return_counts=True)
    inv = inv.ravel()
    p = len(code)
    def quartic(T):
        a = np.broadcast_to(T,(l,)*4)
        return np.bincount(inv,weights=a.ravel(),minlength=p).astype(np.int64)
    singles = []
    for a in map(F,("1/8","3/16","1/4","3/8","1/2","3/4")):
        c = F(3,4)
        b = (2*a+c)/(a+c)**2
        f = [F(1),2/a-b,1/a**2-2*b/a,-b/a**2,-F(9,16)]
        den = lcm(*(x.denominator for x in f))
        f0,f1,f2,f3,fc = [int(x*den) for x in f]
        for i in range(l):
            w0 = B[i,u]
            w1 = w0*B[u,v]
            w2 = w1*B[v,j]
            w3 = w2*B[j,k]
            singles.append(quartic(fc + f0*w0 + f1*w1*B[i,v] +
                                   f2*w2*B[i,j] + f3*w3*B[i,k]))
    forms2 = []
    def add2(A):
        g = int(np.gcd.reduce(np.abs(A).ravel()))
        if g:
            forms2.append(A//g)
    add2(16*B-9)
    for i in range(l):
        x = 1-I[i]
        add2(8*(np.outer(x,B[i])+np.outer(B[i],x))-9)
    for K in nx.find_cliques(nx.from_numpy_array(B)):
        if len(K)==4:
            N = B[:,K]
            Y = N@(4*np.eye(4,dtype=np.int64)-1)@N.T
            add2(16*(4*B+Y)**2-144)
            N = H[:,K]
            add2(12*B-9+16*(H-N@N.T)**2)
    for A,sign in ((B,-1),(H,1)):
        a,U = np.linalg.eigh(A.astype(float))
        R = np.rint(32*U*np.sqrt(np.maximum(sign*a,0))).astype(np.int64)
        T = 1024*A-sign*(R@R.T)
        add2(16*T*T+1024**2*((12*B-9) if sign==1 else -9))
    rng = np.random.default_rng(m)
    for _ in range(60):
        # Four-color assignments are only upper certificates; monochromatic
        # edges are allowed and charged exactly by the quadratic form.
        col = rng.integers(0,4,l)
        weight = rng.uniform(.1,1,l)
        for sweep in range(4):
            for i in rng.permutation(l):
                q = weight*(1+4*B[i])
                q[i] = 0
                col[i] = np.argmin(np.bincount(col,weights=q,minlength=4))
        same = np.equal.outer(col,col)
        add2(np.where(same,5*B,B-1))
    lin = []
    for a,b in [(0,1),(1,8),(1,4)]:
        for t in 16*(b-a)**2*B-9*b*(b-2*a)-9*b*b*I:
            lin.append(t//np.gcd.reduce(abs(t)))
    # Products of two necessary strict inequalities are again strict.
    for i,t in enumerate(lin):
        for s in lin[:i+1]:
            add2(np.outer(t,s)+np.outer(s,t))
    forms2 = np.unique(forms2,axis=0)
    # Exact sparse integer quartics. Dividing columns by their
    # multinomial multiplicities is only an LP preconditioner.
    blocks = [csr_matrix(np.array(singles))]
    initial = list(range(len(singles)))
    nr = len(initial)
    def lift(forms,deg):
        nonlocal nr
        tail = np.array(list(combinations_with_replacement(range(l),4-deg)))
        tailcode = bits[tail].sum(axis=1)
        if deg==2:
            a,b = np.triu_indices(l)
            terms = forms[:,a,b]*(1+(a!=b))
            basecode = bits[a]+bits[b]
        else:
            terms = forms
            basecode = bits
        ids = np.searchsorted(code,tailcode[:,None]+basecode)
        for row in terms:
            which = np.flatnonzero(row)
            col = ids[:,which]
            dat = np.tile(row[which],len(ids))
            ptr = np.arange(len(ids)+1,dtype=np.int32)*len(which)
            blocks.append(csr_matrix((dat,col.ravel(),ptr),shape=(len(ids),p)))
            nr += len(ids)
    lift(forms2,2)
    lift(np.array(lin),1)
    M = vstack(blocks,format="csr",dtype=np.int64)
    del blocks
    r = np.asarray(abs(M).max(axis=1).toarray()).ravel()
    assert r.min()>0
    A = M.multiply((1/r)[:,None]).multiply((1/multiplicity)[None,:]).tocsr()
    # Add homogeneous versions of the quadratic forms as initial rows.
    coarse = csr_matrix(np.array([quartic(T[u,v]) for T in forms2]))
    rr = np.asarray(abs(coarse).max(axis=1).toarray()).ravel()
    AC = coarse.multiply((1/rr)[:,None]).multiply((1/multiplicity)[None,:]).tocsr()
    initial += list(range(len(r),len(r)+len(rr)))
    M = vstack((M,coarse),format="csr")
    A = vstack((A,AC),format="csr")
    r = np.r_[r,rr]
    chosen = np.zeros(len(r),dtype=bool)
    chosen[initial] = True
    beq = csr_matrix(np.r_[np.ones(p),0][None,:])
    for it in range(60):
        remaining = stop-time.monotonic()
        if remaining<.4:
            return False, ("time",it)
        ix = np.flatnonzero(chosen)
        AA = hstack((-A[ix],np.ones((len(ix),1))),format="csr")
        res = linprog(np.r_[np.zeros(p),-1.],A_ub=AA,b_ub=np.zeros(len(ix)),
                      A_eq=beq,b_eq=[1.],bounds=[(0,None)]*p+[(None,None)],
                      method="highs",options={"time_limit":min(12.,remaining)})
        stats["LPs"]+=1
        if not res.success:
            return False,("solver",res.status,it)
        val = res.x[-1]
        if val < -1e-10:
            mu = np.maximum(0,-res.ineqlin.marginals)
            use = np.flatnonzero(mu>0)
            for d in (10**12,10**18):
                out = np.zeros(p,dtype=object)
                for pos in use:
                    row = ix[pos]
                    coef = F(round(d*mu[pos]),int(r[row]))
                    a,b = M.indptr[row:row+2]
                    out[M.indices[a:b]] += coef*M.data[a:b].astype(object)
                if max(out)<0:
                    return True, ("exact strict quartic certificate",len(use),str(max(out)))
        z = res.x[:p]
        violation = A@z
        violation[chosen] = np.inf
        new = np.argsort(violation)[:120]
        new = new[violation[new] < val-2e-10]
        if not len(new):
            return False,("relaxation feasible",it,float(val))
        chosen[new] = True
    return False,("limit",)

proved = {1007}
for group in sorted(classes,key=lambda g:(1007 not in g,-len(g),g[0])):
    m = group[0]
    if 1007 in group:
        proved.update(group)
        continue
    left = 225-(time.monotonic()-start)
    if left<2:
        break
    ok, detail = test(m,min(22.,left))
    if ok:
        proved.update(group)
    print("class",group,"closed",ok,"detail",detail,
          "seconds",round(time.monotonic()-start,1),flush=True)
print("exactly excluded including inherited results",sorted(proved),
      "still open",sorted(set(masks)-proved),"counts",dict(stats))
```
