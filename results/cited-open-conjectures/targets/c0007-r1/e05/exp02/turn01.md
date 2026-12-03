```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import itertools as it
import math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

C = math.comb
pairs = list(it.combinations(range(6), 2))
idx = {p:i for i,p in enumerate(pairs)}
def bit(i,j):
    return idx[tuple(sorted((i,j)))]
ap = sum(1 << bit(i,j) for i,j in zip([0,5,1,4,2],[5,1,4,2,3]))
five = [sum(1 << bit(i,j) for i,j in it.combinations(s,2))
        for s in it.combinations(range(6),5)]
M = np.array([m for m in range(32768)
              if m & ap != ap and all(m & f for f in five)], dtype=np.int32)
e = np.array([int(m).bit_count() for m in M], dtype=np.int64)
print("allowed blue masks by edge count:", np.bincount(e).tolist(), flush=True)

# For each root type store just its incidences (mask column, outsider classes).
parts = [[] for _ in range(64)]
for s in it.combinations(range(6),4):
    t = sum(((M >> bit(i,j)) & 1) << h for h,(i,j) in enumerate(it.combinations(s,2)))
    flags = [16*sum(i<x for i in s) + sum(((M >> bit(i,x))&1)<<h for h,i in enumerate(s))
             for x in range(6) if x not in s]
    for k in range(64):
        w = np.flatnonzero(t==k)
        if len(w):
            parts[k].append(np.array([w,flags[0][w],flags[1][w]],dtype=np.int32))
parts = [np.concatenate(p,axis=1) for p in parts]

# y/C(25,6) sums to 1; multiply a root polynomial by 2*C(21,2).
# Each unordered outsider pair contributes the following integral numerator.
def entry(u,v,b):
    return 840*u*v + 21*(u*u+v*v-(2*b+1)*(u+v)) + 2*b*(b+1)

rows, cuts, seen = [], [], set()
def add(k,a,b):
    key = (k,tuple(a.tolist()),b)
    if key in seen: return
    seen.add(key)
    w,i,j = parts[k]
    vals = entry(a[i],a[j],b)
    # bincount is exact here: small integer summands, at most 15 per column.
    row = csr_matrix(np.bincount(w,weights=vals,minlength=len(M)).astype(np.int64)[None,:])
    rows.append(row)
    cuts.append(key)

def separate(z):
    nz = np.flatnonzero(z>1e-11)
    proposals = []
    for k,(w,i,j) in enumerate(parts):
        h = np.isin(w,nz)
        if not h.any(): continue
        P = np.bincount(80*i[h]+j[h],weights=z[w[h]],minlength=6400).reshape(80,80)
        P = (P+P.T)/(2*P.sum())
        mu = 21*P.sum(axis=1)
        V = 420*P + np.diag(mu) - np.outer(mu,mu)
        d,U = np.linalg.eigh(V)
        best = {}
        def test(a):
            b = math.floor(a@mu+1e-10)
            delta = a@mu-b
            violation = delta*(1-delta) - a@V@a
            if violation>1e-7:
                score = violation/(1+np.dot(a,a))
                best[(tuple(a.tolist()),b)] = score
        for p in np.flatnonzero(mu>1e-10):
            a = np.zeros(80,dtype=np.int64); a[p]=1
            test(a)
        for h0 in np.flatnonzero(d < -1e-9)[:4]:
            u = U[:,h0]/np.max(abs(U[:,h0]))
            for scale in (1,2,4,8):
                test(np.rint(scale*u).astype(np.int64))
        for (a,b),score in sorted(best.items(),key=lambda x:-x[1])[:2]:
            if (k,a,b) not in seen:
                proposals.append((score,k,np.array(a),b))
    for _,k,a,b in sorted(proposals,key=lambda x:-x[0])[:36]:
        add(k,a,b)
    return len(proposals)

# A floating LP proposes cuts/multipliers only; verify the lower bound on
# every allowed mask with an integral residual, including zero-weight masks.
for r in range(10):
    A = vstack(rows,format="csr") if rows else None
    scale = np.maximum(1,A.max(axis=1).toarray().ravel()) if rows else None
    B = -A.multiply((1/scale)[:,None]).tocsr() if rows else None
    sol = linprog(e.astype(float), A_ub=B, b_ub=np.zeros(len(rows)) if rows else None,
                  A_eq=np.ones((1,len(M))), b_eq=[1],bounds=(0,None),method="highs",
                  options={"time_limit":22})
    if not sol.success:
        print(sol.message, flush=True); break
    D = 10**8
    lam = np.maximum(0,np.rint(-sol.ineqlin.marginals*D/scale)).astype(np.int64) if rows else []
    rem = e*D - (A.T@lam if rows else 0)
    # 177100/C(23,4) = 20.
    bound = Fraction(20*int(rem.min()),D)
    print("round",r,"cuts",len(rows),"support",np.count_nonzero(sol.x>1e-9),
          "blue edge lower bound (checked)",str(bound),"LP approx",20*sol.fun,flush=True)
    if bound>87:
        print("dual D",D,"nonzero cuts (type,sparse a,b,numerator):",
              [(k,[(i,v) for i,v in enumerate(a) if v],b,int(l))
               for (k,a,b),l in zip(cuts,lam) if l],flush=True)
        if bound>90: break
    if not separate(sol.x): break

# Diagnostic for a possible *primal* certificate. Deleting an all-blue
# six-mask changes only the all-blue four-root moments.
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
n = 25
blue = [0]*n
for h,(i,j) in enumerate(it.combinations(range(n),2)):
    if not ((seed>>h)&1):
        blue[i] |= 1<<j; blue[j] |= 1<<i
def isblue(i,j): return (blue[i]>>j)&1
H = np.zeros((80,80),dtype=np.int64)
roots = 0
for s in it.combinations(range(n),4):
    if not all(isblue(i,j) for i,j in it.combinations(s,2)): continue
    f = [16*sum(i<x for i in s)+sum(isblue(i,x)<<h for h,i in enumerate(s))
         for x in range(n) if x not in s]
    X = np.bincount(f,minlength=80)
    H += np.outer(X,X)-np.diag(X)
    roots += 1
t = sum(all(isblue(i,j) for i,j in it.combinations(s,2)) for s in it.combinations(range(n),6))
# Subtract t copies of mask 32767, scaled to ordered outsider-pair counts.
for s in it.combinations(range(6),4):
    i,j = [16*sum(v<x for v in s)+15 for x in range(6) if x not in s]
    H[i,j]-=t; H[j,i]-=t
Nroot = roots-Fraction(t,14)
mu = H.sum(axis=1)/(20*float(Nroot))
Cov = H/float(Nroot)+np.diag(mu)-np.outer(mu,mu)
print("seed edges",sum(x.bit_count() for x in blue)//2,"K6",t,"blue K4",roots,
      "min adjusted covariance eigenvalue",np.linalg.eigvalsh(Cov)[0],
      "common-blue total first and factorial second:",
      Fraction(int(H[15::16].sum()),20),int(H[15::16,15::16].sum()),flush=True)
```
