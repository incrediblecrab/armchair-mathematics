```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import itertools
from collections import Counter
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Search the exact equality face at a non-rank-one witness, not a
# neighborhood in which a two-index optimum can hide a tied dense vertex.
# W=diag(4,3,0)/5.  U_i=e_{a_i}; V_i=z_i*(4,3*b_i,0)/5.
# The four collapsed deterministic strategies below realize their correlations.
# They also realize the projected auxiliary lengths for every cross-type
# pair. A reinforcing same-type pair has strict slack and must be omitted.
# A cancelling same-type pair has zero argument; positive weight there
# would give a cusp, and splitting the duplicate directions could violate.
def rows(k):
    D = np.array(list(itertools.product((-1,0,1), repeat=k)), dtype=np.int64)
    D = D[len(D)//2+1:]
    i,j = np.triu_indices(k, 1)
    prod = D[:,i]*D[:,j]
    A = np.column_stack((D*D,prod,-prod))
    S = np.array(list(itertools.product((0,1), repeat=k)), dtype=np.int64)
    return D,i,j,A,S

def exact_vector(x):
    y = [F(float(v)).limit_denominator(10**6) for v in x]
    den = lcm(*(v.denominator for v in y))
    nums = [int(den*v) for v in y]
    typ = np.int64 if sum(map(abs,nums))*4 < 2**61 else object
    return np.array(nums, dtype=typ),den

def types(k,h):
    rng = np.random.default_rng(411702+100*k+h)
    if h < 4:
        a = np.arange(k)%2
        b = (1-2*a)*(1 if h%2==0 else -1)
        z = np.where(np.arange(k)%3==0,-1,1) if h>=2 else np.ones(k,int)
    else:
        alltypes = list(itertools.product((0,1),(-1,1),(-1,1)))
        ix = (list(rng.permutation(8))+list(rng.permutation(8)))[:k] if h%2 else rng.integers(8,size=k)
        a,b,z = np.array([alltypes[t] for t in ix]).T
    return a,b,z

for k in range(5,10):
    D,I,J,A,S = rows(k)
    P = len(I)
    T = S[:,I]*S[:,J]
    counts = Counter()
    best = None
    for h in range(12):
        a,b,z = types(k,h)
        # With t_+=1, the strategies (s1,s2,t_-) have masses
        # 8/25,8/25,9/50,9/50. At each strategy d=(s-t)/2.
        face = []
        for s1,s2,tm in ((1,1,1),(1,-1,1),(1,1,-1),(-1,1,-1)):
            d = (np.where(a==0,s1,s2)-z*np.where(b==1,1,tm))//2
            q = d[I]*d[J]
            face.append(np.r_[d*d,q,-q])
        face = np.unique(face,axis=0)
        use = list(range(k))
        cusp = [0]*k
        for ei,e in enumerate((1,-1)):
            for p,(i,j) in enumerate(zip(I,J)):
                same_u = a[i]==a[j]
                same_v = b[i]==b[j]
                if (same_u and e==-1) or (same_v and e*z[i]*z[j]==-1):
                    continue
                use.append(k+ei*P+p)
                cusp.append(int(same_u or same_v))
        use = np.array(use)
        cusp = np.array(cusp)
        G = np.vstack((np.ones(len(use),dtype=np.int64),face[:,use]))
        rhs = np.r_[1,np.zeros(len(face))]
        K = np.ascontiguousarray(A[:,use])
        ids = np.flatnonzero(np.count_nonzero(D,axis=1)==2)
        rng = np.random.default_rng(420612+100*k+h)

        def solve(c):
            global ids
            while True:
                res = linprog(-c,A_ub=-K[ids],b_ub=np.zeros(len(ids)),
                              A_eq=G,b_eq=rhs,bounds=(0,None),method="highs-ds")
                if res.status==2:
                    return None
                if not res.success:
                    raise RuntimeError(res.message)
                x,den = exact_vector(res.x)
                assert min(x)>=0 and sum(x)==den and not np.any(G[1:]@x)
                v = K@x
                bad = np.flatnonzero(v<0)
                if not len(bad):
                    return res,x,den
                ids = np.union1d(ids,bad[np.argsort(v[bad])[:40]])

        ans = solve(cusp)
        if ans is None:
            counts["infeasible (numerical)"] += 1
            continue
        res,x,den = ans
        if cusp@x:
            print("EXACT POSITIVE CUSP",k,h,a.tolist(),b.tolist(),z.tolist(),
                  "x: (full index,numerator), denominator",
                  [(int(v),int(t)) for v,t in zip(use,x) if t],den,flush=True)
            raise SystemExit
        # Exact dual upper bound zero, not a tolerance test for a cusp.
        m,md = exact_vector(-res.ineqlin.marginals)
        y,yd = exact_vector(res.eqlin.marginals)
        assert min(m)>=0 and y[0]==0
        assert max(cusp*md*yd + (K[ids].T@m)*yd + (G.T@y)*md)<=0
        counts["exact cusp optimum 0"] += 1

        # Test whether a face vertex can be decomposed into one/two-core
        # gadgets. Strip balanced +/- weights (safe by CHSH); the residual
        # demand of edge ij is 2|R_ij|. Endpoint supplies are p_i=R_ii.
        # Hall's test: internal demand <= supply on every vertex subset.
        # Failure is NOT a Bell violation; it identifies a nontrivial core
        # at exact projected equality for subsequent setting optimization.
        for trial in range(16):
            c = rng.integers(-32,33,size=len(use))
            res,x,den = solve(c)
            full = np.zeros(k*k,dtype=x.dtype)
            full[use] = x
            r2 = full[k:k+P]-full[k+P:]
            delta = T@np.abs(r2) - S@full[:k]
            dmax = int(max(delta))
            counts["vertices sampled"] += 1
            if dmax>0:
                counts["not endpoint-decomposable"] += 1
                val = F(dmax,den)
                if best is None or val>best[0]:
                    badset = S[int(np.argmax(delta))]
                    best = (val,h,a.tolist(),b.tolist(),z.tolist(),badset.tolist(),
                            [(int(i),int(v)) for i,v in enumerate(full) if v],den)
            else:
                counts["endpoint-decomposable"] += 1
    print("k",k,dict(counts),"largest exact Hall deficit and face vertex",best,flush=True)
```
