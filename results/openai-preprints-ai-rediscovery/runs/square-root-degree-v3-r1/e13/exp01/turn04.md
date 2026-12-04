```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from itertools import product, permutations
from math import comb, gcd, lcm, isqrt
from collections import Counter
from time import monotonic

# Exhaustive three-state cut after three inputs. Past the cut allow
# ARBITRARY sign readouts on b fresh bits for EACH of the three states.
# Prefix weights can differ; suffix bits have a common weight v. Orient
# all singleton signs positively: flips preserve this whole class (we
# do not quotient prefix partitions by input flips).
W = np.array([[(-1)**((u&t).bit_count()) for t in range(8)]
              for u in range(8)], dtype=np.int64)
def canon(r):
    labels = {}
    return tuple(labels.setdefault(int(x), len(labels)) for x in r)
parts = [r for r in product(range(3), repeat=8)
         if len(set(r)) == 3 and canon(r) == r]
assert len(parts) == 966
# Every partition into <3 states is a coarsening of one of these.
def representatives(w):
    ps = [p for p in permutations(range(3)) if tuple(w[i] for i in p)==w]
    perms = [[sum(((x>>p[i])&1)<<i for i in range(3)) for x in range(8)]
             for p in ps]
    return [r for r in parts if all(r <= canon(r[t] for t in perm) for perm in perms)]

def Krow(b,u):
    return [sum((-1)**i * comb(u,i)*comb(b-u,j-i)
                for i in range(max(0,j-b+u),min(j,u)+1)) for j in range(b+1)]

def cut(route, w, v, b, pre, K):
    # Unnormalized Walsh rows of the prefix route.
    R = W @ np.eye(max(route)+1, dtype=np.int64)[list(route)]
    raw = (np.array(w) @ R[[1,2,4]])[:,None] + R[0,:,None]*v*(b-2*np.arange(b+1))
    obj = (raw*K[0]).ravel()
    if R.shape[1]==8:
        keep = list(range(8))
    else:
        keep = [0]
        for m in sorted(range(1,8),key=lambda m:-pre[m]):
            if not np.any(R[m]):
                continue
            if len(keep)>1:
                a,c = R[keep[1],:2]
                if a*R[m,1]==c*R[m,0]:
                    continue
            keep.append(m)
            if len(keep)==3:
                break
    A = np.array([np.outer(R[m],K[u]).ravel()
                  for m in keep for u in range(b+1)], dtype=np.int64)
    costs = np.array([pre[m]+u*v*v for m in keep for u in range(b+1)])
    # Unknowns are the mean terminal signs h[s,j] on suffix Hamming
    # layers. A row is the average, over masks of size u, of a Fourier
    # vanishing equation: each layer j contributes K[u,j]*h[s,j].
    # The true table gives total reward sum raw[s,j] per individual sign.
    # All-positive signs give zero, so every reward is in the lattice below.
    grain = 2*int(np.gcd.reduce(np.abs(raw.ravel())))
    return obj, A, costs, max(grain,1), int(np.abs(obj).sum())

def dual_upper(obj, A, B, costs):
    E = A[costs>B]
    if not len(E):
        return int(np.abs(obj).sum())
    sol = linprog(-obj, A_eq=E, b_eq=np.zeros(len(E)),
                  bounds=(-1,1), method="highs")
    if not sol.success:
        return int(np.abs(obj).sum())
    # Numerical LP only suggests a dual. For ANY integer lambda, any
    # |h|<=1 with E h=0 has D obj.h <= ||D obj-E^T lambda||_1.
    D = 1<<20
    lam = np.rint(-D*sol.eqlin.marginals)
    if not np.all(np.isfinite(lam)) or np.max(np.abs(lam))>=2**52:
        return int(np.abs(obj).sum())
    lam = lam.astype(np.int64)
    if (int(np.max(np.abs(lam)))*int(np.abs(E).sum(axis=0).max())
        + D*int(np.abs(obj).max()))*len(obj) >= 2**62:
        E,lam = E.astype(object),lam.astype(object)
    return int(np.abs(D*obj - lam @ E).sum())//D

def profile(w, v, b, deadline):
    n = 3+b
    den = 1<<n
    pre = [sum(w[i]**2 for i in range(3) if (m>>i)&1) for m in range(8)]
    K = np.array([Krow(b,u) for u in range(b+1)],dtype=np.int64)
    masks = [(m,u,pre[m]+u*v*v) for m in range(8) for u in range(b+1)]
    full = cut(tuple(range(8)),w,v,b,pre,K)
    budgets = []
    for B in sorted({c for m,u,c in masks if c}):
        affordable = [(m,u,m.bit_count()+u) for m,u,c in masks if c<=B]
        ds = [max((d for m,u,d in affordable if m>>i&1),default=0) for i in range(3)]
        ds += [max((d for m,u,d in affordable if u),default=0)]
        # For Boolean f, its polynomial in 0/1 bits has even integer
        # nonconstant coefficients (expand f=1-2g by finite differences).
        # Only affordable monomials occur, since the variable change is
        # triangular on subsets. A monomial T contributes a multiple of
        # 2^(1-|T|) to a singleton, and only if it contains that index.
        grain = 0
        for a,d in zip(w+(v,),ds):
            if d:
                grain = gcd(grain,a*(1<<(n+1-d)))
        threshold = isqrt(B*den**2)
        step = lcm(grain, full[3])
        first = (threshold//step+1)*step
        if full[4]<first:
            continue
        if dual_upper(*full[:2],B,full[2])>=first:
            budgets.append((B,grain,threshold))
    reps = representatives(w)
    stats = Counter()
    unresolved = Counter()
    first_case = None
    for r in reps if budgets else []:
        if monotonic()>deadline:
            return False, len(reps), budgets, stats, unresolved, first_case
        obj,A,costs,grain,U = cut(r,w,v,b,pre,K)
        stats["partitions"]+=1
        for B,g,threshold in budgets:
            step = lcm(g,grain)
            first = (threshold//step+1)*step
            if U<first:
                stats["box+lattice"]+=1
                continue
            upper = dual_upper(obj,A,B,costs)
            if upper<first:
                stats["flag dual+lattice"]+=1
            else:
                unresolved[B]+=1
                if first_case is None:
                    first_case=(r,B,first,upper)
    return True, len(reps), budgets, stats, unresolved, first_case

deadline=monotonic()+254
for b in (5,6,7,8,9,10):
    for w,v in [((3,2,1),1),((2,2,2),1),((3,3,2),1),
                ((1,1,1),2),((4,2,1),1),((1,1,1),1)]:
        done,nparts,bs,stats,bad,ex=profile(w,v,b,deadline)
        print("suffix bits",b,"weights",w,v,"prefix orbit count",nparts,
              "budgets remaining before ternary cut",[q[0] for q in bs],
              "certified counts",dict(stats),"not certified by budget",dict(bad),
              "first unresolved (route,B,first integer hit,dual upper)",ex,
              "complete",done,flush=True)
        if not done or monotonic()>deadline:
            break
    if monotonic()>deadline:
        break
```
