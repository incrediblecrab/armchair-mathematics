```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

from functools import lru_cache
from itertools import permutations, combinations_with_replacement
from math import comb, gcd
from functools import reduce
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def K(c, i, j):
    if min(i, j) < 0 or i+j > sum(c):
        return 0, 0
    if not sum(c):
        return 1, 0
    t = next(k for k in range(3) if c[k])
    d = tuple(x-(k == t) for k,x in enumerate(c))
    def rot(z,k):
        a,b = z
        return ((a,b),(-b,a-b),(b-a,-a))[k%3]
    return tuple(map(sum, zip(K(d,i,j), rot(K(d,i-1,j),t), rot(K(d,i,j-1),2*t))))

def sieve(r,s):
    m = (21+2*r-s)//2
    us = [(0,)] if s == 1 else [(0,0,0),(0,0,1),(0,1,2)]
    tot = [(3**r-1)//2] if s == 1 else [(3**(r-2)-1)//2,3**(r-1),3**(r-2)]
    cs = [(m-i-j,i,j) for i in range(m+1) for j in range(m-i+1)]
    cols = [(h,c) for h,u in enumerate(us) for c in cs
            if (h != 0 or c[1] <= c[2]) and (h != 2 or c[0]>=c[1]>=c[2])
            and 2*m+s-max(2*c[t]+u.count(t) for t in range(3)) >= 3]
    G = np.array([h for h,c in cols])
    perm = [list(permutations(u)) for u in us]
    B,M,F,rows = [],[],[],[]
    for b in combinations_with_replacement(range(3),s):
        neg = tuple(sorted(-v%3 for v in b))
        ph = [[sum(x*y for x,y in zip(b,p))%3 for p in P] for P in perm]
        for _,i,j in cs:
            if (sum(b)+i+2*j)%3 or (b,i,j)>(neg,j,i):
                continue
            wt = sum(v!=0 for v in b)+i+j
            if not wt:
                continue
            bad = (wt <= 3 or (2 not in b and sum(b)+i+2*j == 21)
                   or (2 not in neg and sum(neg)+j+2*i == 21))
            row = []
            for h,c in cols:
                A,D = K(c,i,j)
                tr = (2*A-D,-A-D,2*D-A)
                row.append(sum(tr[k] for k in ph[h]))
            M.append(row)
            B.append(len(perm[0])*comb(m,i)*comb(m-i,j))
            F.append(bad)
            rows.append((b,i,j))
    M,B,F = np.array(M),np.array(B),np.array(F)
    ix = np.r_[np.arange(len(B)),np.flatnonzero(F)]
    sg = np.r_[-np.ones(len(B),int),np.ones(sum(F),int)]
    E = (G==np.arange(len(us))[:,None]).astype(int)
    res = linprog(np.r_[np.zeros(len(cols)),1.0],
                  A_ub=np.c_[M[ix]*(sg/B[ix])[:,None],-np.ones(len(ix))],b_ub=-sg,
                  A_eq=np.c_[E,np.zeros(len(us))],b_eq=tot,bounds=(0,None),method="highs-ds")
    if not res.success or res.fun < 1e-8:
        print((r,s,m),"unseparated",res.message, res.fun,flush=True)
        return
    # Search for small integer certificates; all acceptance arithmetic uses Python ints.
    y = np.maximum(0,-res.ineqlin.marginals)/B[ix]
    for e in range(16):
        for factor in (1,2,5):
            w = np.zeros(len(B),np.int64)
            np.add.at(w,ix,sg*np.rint(factor*10**e*y).astype(np.int64))
            g = reduce(gcd,map(int,w),0)
            if not g:
                continue
            w //= g
            assert np.all(w[~F] <= 0)
            z = w.astype(object)
            scores = z@M
            mins = [int(min(scores[G==h])) for h in range(len(us))]
            const = int(z@B)
            gap = const+sum(n*v for n,v in zip(tot,mins))
            if gap > 0:
                print((r,s,m),"cols/rows/forced",len(cols),len(rows),sum(F),
                      "exact constant/minima/gap",const,mins,gap,
                      "support",np.count_nonzero(w),"max |w|",max(abs(w)),flush=True)
                if np.count_nonzero(w) <= 12:
                    print("weights",[(rows[k],int(w[k])) for k in np.flatnonzero(w)],flush=True)
                return
    print((r,s,m),"no verified separator",flush=True)

# Removing at most two terms outside a hyperplane reduces to one of these profiles:
# two singleton deletions leave one singleton; one singleton deletion can be
# followed by deleting a single copy at a doubled site; a doubled-site deletion
# preserves the singleton count. Rank <= 2 has too few distinct sites.
for r in range(3,8):
    for s in ((1,3) if r <= 6 else (3,)):
        sieve(r,s)
```
