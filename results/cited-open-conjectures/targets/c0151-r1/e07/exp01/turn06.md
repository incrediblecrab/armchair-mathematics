```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import networkx as nx
from scipy.optimize import linprog
from itertools import combinations
from fractions import Fraction as F

# Test the ENTIRE equal-point-degree slice of KG(9,2), not only the
# segments of turn 5. Normalize sum(w)=1 and lift Z_ef=w_e*w_f.
E = list(combinations(range(9), 2))
k = len(E)
U = np.array([[int(v in e) for v in range(9)] for e in E])
H = U @ U.T - np.eye(k, dtype=int)
I = np.eye(k, dtype=int)
S = 128

def run(parts):
    # The vertices of the regular slice are x/9, where x is a cover by
    # doubled edges and odd cycles. Choose x maximizing x.w; x.w >= 9||w||².
    # Incidence failure implies ||w||²>5/36, hence ||x||²>45/4 by Cauchy.
    # Only the following two cover types survive.
    g = nx.Graph()
    i = 0
    x = np.zeros(k, dtype=int)
    for d in parts:
        for j in range(1 if d == 2 else d):
            e = tuple(sorted((i+j, i+(j+1)%d)))
            g.add_edge(*e)
            x[E.index(e)] = 2 if d == 2 else 1
        i += d
    assert np.all(x@U == 2) and x@x > 45/4
    perms = np.array([[E.index(tuple(sorted((p[u],p[v])))) for u,v in E]
                      for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()])
    O = np.full((k,k), -1, dtype=int)
    nc = 0
    for i,j in zip(*np.triu_indices(k)):
        if O[i,j] < 0:
            a,b = perms[:,i],perms[:,j]
            O[a,b] = O[b,a] = nc
            nc += 1
    count = np.bincount(O.ravel())
    reps = [i for i in range(k) if min(perms[:,i]) == i]

    # z is the vector of total masses in symmetric pair orbits, sum(z)=1.
    # Store every linear form by exact integer orbit sums and a denominator.
    def row(Q, den=1):
        nums = np.zeros(nc, dtype=np.int64)
        np.add.at(nums, O.ravel(), Q.ravel())
        return (tuple(map(int,nums)), den)
    def lifted(i, v):
        Q = np.zeros((k,k), dtype=int)
        Q[i,:] = v
        return row(Q)
    eq = list(dict.fromkeys(lifted(i,9*U[:,v]-2) for i in reps for v in range(9)))
    pos = list(dict.fromkeys(lifted(i,4*x-5) for i in reps))
    pos.append(row(np.broadcast_to(x,(k,k))-9*I))
    scores = [row(8*H+4*I-3)]
    def floats(r):
        return np.array(r[0], float)/(count*r[1])

    # Exact replay of the floating LP dual. For simplex z, a vector of
    # coefficients bounds its linear form below by its smallest coordinate.
    def exact_lower(sol):
        ns = len(scores)
        mu = np.maximum(0,-sol.ineqlin.marginals)
        rnd = lambda t: F(round(float(t)*10**10),10**10)
        alpha = [rnd(u) for u in mu[:ns]]
        total = sum(alpha)
        if not total:
            return None
        terms = [(a/total,r) for a,r in zip(alpha,scores)]
        terms += [(-rnd(b)/total,r) for b,r in zip(mu[ns:],pos)]
        terms += [(-rnd(c)/total,r) for c,r in zip(sol.eqlin.marginals[1:],eq)]
        coeff = [F(0)]*nc
        for a,(nums,d) in terms:
            if a:
                for j,q in enumerate(nums):
                    coeff[j] += a*q/d
        return min(c/int(m) for c,m in zip(coeff,count))

    for it in range(100):
        M = np.array([floats(r) for r in scores] + [-floats(r) for r in pos])
        Aeq = np.vstack([np.ones(nc)]+[floats(r) for r in eq])
        lp = linprog(np.r_[np.zeros(nc),1.],
                     A_ub=np.c_[M, np.r_[-np.ones(len(scores)),np.zeros(len(pos))]],
                     b_ub=np.zeros(len(M)),
                     A_eq=np.c_[Aeq,np.zeros(len(Aeq))],
                     b_eq=np.r_[1.,np.zeros(len(eq))],
                     bounds=[(0,None)]*nc+[(None,None)],method="highs")
        assert lp.success, lp.message
        if lp.fun > 1e-8:
            lb = exact_lower(lp)
            if lb is not None and lb > 0:
                print(parts, "all weights in this cap certified;",
                      "16*slack/n² >=", lb, "counts: orbits, scores, cuts, iterations",
                      nc,len(scores),len(pos),it,flush=True)
                return
        Z = (lp.x[:nc]/count)[O]

        # Valid cuts: x maximizes every column's pairing before averaging.
        added = 0
        for i in reps:
            opt = linprog(-Z[i], A_eq=U.T,b_eq=np.full(9,2),
                          bounds=(0,None),method="highs")
            assert opt.success
            y = np.rint(opt.x).astype(int)
            assert np.all(y>=0) and np.all(y@U==2)
            if (y-x)@Z[i] > 1e-9:
                cut = lifted(i,x-y)
                if cut not in pos:
                    pos.append(cut)
                    added += 1
        # The symmetrized lift is PSD too.
        vals,V = np.linalg.eigh(Z)
        for v in V[:,vals < -1e-7].T:
            b = np.rint(64*v).astype(int)
            cut = row(np.outer(b,b),4096)
            if b@Z@b < -1e-6 and cut not in pos:
                pos.append(cut)
                added += 1

        # Exact Gram trial proposed by weighted least squares against Z.
        P = U@U.T/2
        Y = P.copy()
        for j in range(160):
            vals,V = np.linalg.eigh(Y-(Z/Z.max())*(Y-H))
            new = (V*np.maximum(vals,0))@V.T
            Y = new + j/(j+3)*(new-P)
            P = new
        vals,V = np.linalg.eigh(P)
        G = np.rint(S*V*np.sqrt(np.maximum(vals,0))).astype(np.int64)
        R = S*S*H-G@G.T
        score = row((12*H-3)*S**4-16*R**2,S**4)
        if floats(score)@lp.x[:nc] > lp.fun+1e-8 and score not in scores:
            scores.append(score)
            added += 1
        if it%10==0 or not added:
            print(parts,"iteration",it,"relaxed minimum",lp.fun,
                  "new constraints",added,flush=True)
        if not added:
            break
    print(parts,"unresolved relaxation; not a graph counterexample",flush=True)

for parts in [(2,2,2,3),(2,2,5)]:
    run(parts)
```
