```python
import time
from collections import Counter
from itertools import combinations

import networkx as nx
import numpy as np
import sympy as sp

start = time.monotonic()
G = nx.from_graph6_bytes(br"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{")
t = np.array([272,197,759,720,1064,998,1200,768,811,177,
              215,665,783,794,712,1079,1078,820,941,1029], dtype=np.int64)
B = nx.to_numpy_array(G, dtype=np.int64)
H = 1-B
w = t*t
n = int(w.sum())
h = len(w)
assert n == 13236214 and max(map(len,nx.find_cliques(G))) == 4

# Independent exact spectral audit of the highest-scoring
# complement-connected, budget-unsplittable sample from turn 2.
def isolate(A, sign):
    M = sp.Matrix((A*w).tolist())
    p = M.charpoly().as_poly()
    lo = hi = sp.S.Zero
    count = 0
    for (a,b),mult in p.intervals(eps=sp.Rational(1,10**10)):
        if sign < 0:
            a,b = -b,-a
        if b <= 0:
            continue
        assert a > 0
        count += mult
        lo += mult*a*a
        hi += mult*b*b
    return count,lo/n**2,hi/n**2

def outward(lo,hi):
    return int(sp.floor(10**12*lo)),int(sp.ceiling(10**12*hi))

pc,pl,pu = isolate(B,1)
mc,ml,mu = isolate(H,-1)
T = sp.Rational(int(w @ B @ w),n*n)
D = sp.Rational(3,4)-T
print("exact root isolation, units 10^-12:",
      "positive count",pc,"P/n²",outward(pl,pu),
      "negative complement count",mc,"s-(J-A)/n²",outward(ml,mu),
      "D/n²",D,"s-(J-A)/D",outward(ml/D,mu/D),flush=True)

# Rather than just retest that isolated point, vary ANY THREE of its
# cell masses independently from zero to infinity, leaving only the
# ratios among the other 17 fixed. Certify the full four-ray cone.
# Direct upper: P <= ||sqrt(W)(B+Y)sqrt(W)||_F² for Y PSD.
# Complement upper: P <= 3*w'Bw/4 + ||sqrt(W)(H-Y)sqrt(W)||_F².
d = 128
d4 = d**4
prec = 10**6
stats = Counter()
miss = []

def forms(weight):
    weight = np.asarray(weight,dtype=float)
    weight /= weight.sum()
    r = np.sqrt(weight)
    ans = []
    for A,sg in ((H,1),(B,-1)):
        a,U = np.linalg.eigh(A*np.outer(r,r))
        keep = sg*a > 1e-6
        F = (A @ (r[:,None]*U[:,keep])) / np.sqrt(sg*a[keep])
        F /= np.maximum(1,np.linalg.norm(F,axis=1)/2)[:,None]
        R = np.rint(d*F).astype(np.int64)
        residual = d*d*A - sg*(R@R.T)
        M = 16*residual**2 + d4*((12*B-9) if sg==1 else -9)
        ans.append((M,"complement" if sg==1 else "direct"))
    return ans

globalforms = forms(w.copy()) + forms(np.ones(h)) + [((16*B-9)*d4,"trace")]
I = np.eye(4,dtype=np.int64)

def cover(S):
    S = np.array(S)
    rest = w.copy()
    rest[S] = 0
    b = int(rest.sum())
    # U's columns are equal-total-mass integer generators; reducing a
    # quadratic to these columns and rounding each coefficient UP is safe.
    U = np.zeros((h,4),dtype=np.int64)
    U[S,np.arange(3)] = b
    U[:,3] = rest
    Uo = U.astype(object)
    denom = b*b*d4
    pool = []
    def add(items):
        for M,label in items:
            A = Uo.T @ M.astype(object) @ Uo
            K = np.asarray(-((-prec*A)//denom),dtype=np.int64)
            pool.append((K,label))
    add(globalforms)
    todo = [(I,0)]
    visited = 0
    while todo:
        V,depth = todo.pop()
        visited += 1
        if visited>1000 or time.monotonic()-start>215:
            return False
        norm = V.sum(axis=1)
        def evalform(K):
            if int(np.max(abs(K)))*int(max(norm))**2 >= 2**61:
                Vo = V.astype(object)
                return Vo @ K.astype(object) @ Vo.T
            return V @ K @ V.T
        def choose(items):
            rank = None
            for K,label in items:
                v = evalform(K)
                if v.max() <= 0:
                    stats["certified leaves: "+label] += 1
                    return True,None
                val = np.asarray(v,dtype=float)/np.outer(norm,norm)
                merit = float(val.max())
                if rank is None or merit < rank[0]:
                    rank = (merit,val)
            return False,rank
        ok,rank = choose(pool)
        if ok:
            continue
        # The floating eigenproblem only proposes the integer Gram factor.
        # The acceptance test on every leaf is entirely integer arithmetic.
        at = np.mean(V/norm[:,None],axis=0)
        add(forms(U @ at))
        ok,other = choose(pool[-2:])
        if ok:
            continue
        if depth>=24:
            return False
        val = min((rank,other),key=lambda x:x[0])[1]
        geo = V/norm[:,None]
        a,c = max(combinations(range(4),2),
                  key=lambda ij: (max(0,val[ij]) + .03*prec) *
                                  np.linalg.norm(geo[ij[0]]-geo[ij[1]]))
        mid = V[a]+V[c]
        mid //= np.gcd.reduce(mid)
        for i in (a,c):
            VV = V.copy()
            VV[i] = mid
            todo.append((VV,depth+1))
        stats["greatest split depth"] = max(stats["greatest split depth"],depth+1)
    return True

for S in combinations(range(h),3):
    if time.monotonic()-start>215:
        break
    if cover(S):
        stats["proved three-cell cones"] += 1
    else:
        miss.append(S)
    stats["attempted three-cell cones"] += 1
print("of 1140 three-cell cones:",dict(stats),
      "unresolved",len(miss),"examples",miss[:8],
      "seconds",round(time.monotonic()-start,1))
```
