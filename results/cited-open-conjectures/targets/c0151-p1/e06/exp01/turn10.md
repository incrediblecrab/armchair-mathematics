```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy import sparse
from scipy.optimize import linprog

# Solve for the Gram mixture directly, rather than hoping it is in a bank.
# p_ij = probability of equal colors in a mixture of pure 3-colorings.
# With Y_ij=p_ij-1/3 the off-diagonal margin (4-9(Aij+Yij)^2)/3 is
# f_e(p)=1-e+(2-6e)p-3p^2. The diagonal margin is identically zero.
# LP secants UNDERestimate f. Floating LP output only proposes a mixture;
# integer evaluation of f at ALL corners is the sole box acceptance test.
names = ("H@Q}~Zr","H@UmfB~","H@Um~Zr","H@U}vZr","HBY}~Rp","HB]lmZR","HImunV{")
K, D = 360360, 32
n = 9
ii,jj = np.triu_indices(n,1)
m = len(ii)
cc = [()]
for i in range(n):
    cc = [s+(j,) for s in cc for j in range(min(3,max(s,default=-1)+2))]
colors = np.array(cc)
same = (colors[:,ii]==colors[:,jj]).astype(np.int64)
eye = sparse.eye(m,format="csr")

def run(name, budget):
    start = time.monotonic()
    g = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(g,dtype=np.int64)
    e = A[ii,jj]
    autos = [tuple(f[i] for i in range(n))
             for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    pairs = [(h,j) for h in range(n) for j in range(n) if h!=j
             and (h,j)==min((f[h],f[j]) for f in autos)]
    # For any balanced complete tripartite corner, a feasible Gram must
    # restrict to the exact equilateral Gram there. Enforce this by
    # removing impure colorings only when such a corner is actually present.
    balanced = []
    for S in range(1,1<<n):
        I = [i for i in range(n) if S>>i&1]
        if len(I)%3:
            continue
        a = A[np.ix_(I,I)]
        classes = np.unique(a,axis=0)
        if (len(classes)==3 and np.all(a.sum(axis=1)==2*len(I)//3)
                and all(a[i,j]==int(np.any(a[i]!=a[j])) for i,j in combinations(range(len(I)),2))):
            balanced.append((S, e*((S>>ii)&1)*((S>>jj)&1)))
    stats = Counter()
    failures = []
    covered = 0
    first = None
    for h,pivot in pairs:
        if time.monotonic()-start>=budget:
            break
        tail = [v for v in range(n) if v not in (h,pivot)]
        V0 = same[same@(e*((ii==h)|(jj==h)))==0]
        saved = []
        visits = [0]
        def visit(lo,hi,depth):
            nonlocal first
            visits[0] += 1
            stats["boxes"] += 1
            ends = np.array(list(product(*zip(lo,hi))),dtype=np.int64)
            w = np.full((len(ends),n),D,dtype=np.int64)
            w[:,tail] = ends
            W = w[:,ii]*w[:,jj]
            if any(np.min(W@f)>=0 for f in saved):
                stats["reused boxes"] += 1
                return True
            restrict = np.zeros(m,dtype=np.int64)
            for S,edges in balanced:
                if not ((S>>h)&(S>>pivot)&1):
                    continue
                if all((D if (S>>v)&1 else 0) in (l,r) for v,l,r in zip(tail,lo,hi)):
                    restrict |= edges
            V = V0[V0@restrict==0] if restrict.any() else V0
            danger = None
            if len(V):
                # If no edge in a corner can be improper, every summand
                # is nonnegative; don't let its zero slack obscure the LP.
                possible = (V.max(axis=0)*e).astype(bool)
                use = np.any(W[:,possible]!=0,axis=1)
                WW = W[use].astype(float)
                def check(c):
                    p = c@V
                    f = (1-e)*K**2+(2-6*e)*K*p-3*p*p
                    z = W@f
                    if np.min(z)>=0:
                        saved.append(f)
                        return True
                    return False
                if not len(WW):
                    c = np.zeros(len(V),dtype=np.int64)
                    c[0] = K
                    assert check(c)
                    stats["proper boxes"] += 1
                    return True
                WW /= WW.sum(axis=1)[:,None]
                count = len(V)
                # variables: mixture coefficients, p, a lower margin on
                # each pair, and a common normalized corner slack.
                EQ = sparse.bmat([
                    [sparse.csr_matrix(np.ones((1,count))),sparse.csr_matrix((1,m)),
                     sparse.csr_matrix((1,m)),sparse.csr_matrix((1,1))],
                    [sparse.csr_matrix(V.T),-eye,sparse.csr_matrix((m,m)),sparse.csr_matrix((m,1))]
                ],format="csr")
                bottom = sparse.hstack([sparse.csr_matrix((len(WW),count+m)),
                    sparse.csr_matrix(-WW),np.ones((len(WW),1))],format="csr")
                obj = np.zeros(count+2*m+1)
                obj[-1] = -1
                bounds = [(0,None)]*count+[(0,1)]*m+[(-7,2)]*m+[(None,.025)]
                for grid in (3,8):
                    rows = []
                    rhs = []
                    for j in range(grid):
                        slope = 2-6*e-3*(2*j+1)/grid
                        intercept = 1-e+3*j*(j+1)/grid**2
                        rows.append(sparse.hstack([sparse.csr_matrix((m,count)),-sparse.diags(slope),
                                                   eye,sparse.csr_matrix((m,1))]))
                        rhs.append(intercept)
                    result = linprog(obj,A_ub=sparse.vstack(rows+[bottom],format="csr"),
                                     b_ub=np.concatenate(rhs+[np.zeros(len(WW))]),
                                     A_eq=EQ,b_eq=np.r_[1.,np.zeros(m)],bounds=bounds,method="highs")
                    stats["LPs"] += 1
                    if not result.success:
                        stats["LP proposal unavailable"] += 1
                        break
                    raw = np.maximum(0,result.x[:count])
                    raw *= K/raw.sum()
                    c = np.floor(raw).astype(np.int64)
                    left = K-int(c.sum())
                    if left:
                        c[np.argsort(c-raw)[:left]] += 1
                    assert c.min()>=0 and int(c.sum())==K
                    if check(c):
                        stats["fitted boxes"] += 1
                        return True
                    danger = -result.ineqlin.marginals[-len(WW):]
                    if result.x[-1]<-.035:
                        break
            if depth>=12 or visits[0]>=95 or time.monotonic()-start>=budget:
                if first is None:
                    first = (h,pivot,tuple(lo),tuple(hi))
                return False
            span = np.subtract(hi,lo)
            if np.max(span)<2:
                return False
            if danger is not None and danger.sum()>0:
                x = (ends[use]-np.array(lo))/np.maximum(1,span)
                avg = danger@x/danger.sum()
                score = span*(.15+4*avg*(1-avg))
            else:
                score = span.astype(float)
            j = int(np.argmax(np.where(span>=2,score,-1)))
            l,r = list(lo),list(hi)
            l[j] = r[j] = (lo[j]+hi[j])//2
            return visit(lo,tuple(r),depth+1) and visit(tuple(l),hi,depth+1)
        good = visit((0,)*len(tail),(D,)*len(tail),0)
        if good:
            covered += len({(f[h],f[pivot]) for f in autos})
        else:
            failures.append((h,pivot))
    print(name,"covered ordered largest/runner-up pairs",covered,"/",n*(n-1),
          "orbits total",len(pairs),"failed tested orbits",failures,
          "first unresolved box",first,dict(stats),flush=True)
    if first:
        h,j,lo,hi = first
        w = np.full(n,2*D,dtype=np.int64)
        w[[v for v in range(n) if v not in (h,j)]] = np.add(lo,hi)
        s = np.sqrt(w/w.sum())
        lam,Q = np.linalg.eigh(s[:,None]*A*s)
        def gram(sign):
            Z = np.rint(1200*Q*np.sqrt(np.maximum(sign*lam,0))/s[:,None]).astype(np.int64)
            return (Z@Z.T).astype(object)
        W = np.outer(w,w).astype(object)
        H = gram(1)
        L,H2 = int((W*A*H).sum()),int((W*H**2).sum())
        low = Fraction(L**2,int(w.sum())**2*H2) if L>0 else Fraction(0)
        high = Fraction(int((W*(1200**2*A+gram(-1))**2).sum()),int(w.sum())**2*1200**4)
        print("  centroid weights",w.tolist(),"exact normalized interval",str(low),str(high),flush=True)
        if low>Fraction(4,9):
            print("  CROSSING",name,"omega",max(map(len,nx.find_cliques(g))),
                  "integer Gram",H.tolist(),"L,H2",L,H2,flush=True)
    return covered

total = sum(run(name,31) for name in names)
print("9-cell new twin-free cores: certified top-pair domains",total,"/ 504")
```
