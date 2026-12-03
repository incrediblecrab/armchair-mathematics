```python
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import itertools
import numpy as np
from scipy.optimize import linprog

# Cover all binary re-encodings at once via the cost order. Sort the
# nonnegative weights r1 >= ... >= rn. Mask t is no more expensive than
# s for EVERY such r iff each prefix contains at most as many bits of t
# as of s (summation by parts applied to r_i^2).
def cheaper(t,s,n):
    return all((t & ((1<<j)-1)).bit_count() <= (s & ((1<<j)-1)).bit_count()
               for j in range(1,n+1))

# Work with odd supports only: the odd part of f is bounded by 1, retains
# all singletons, and its Fourier support is contained in that of f.
# Include every singleton (otherwise use the pinning reduction). Generate
# all downward ideals of possible odd supports in the sorted cost order.
def ideals(n):
    U = sorted((s for s in range(1<<n) if s.bit_count() >= 3 and s.bit_count()%2),
               key=lambda s:sum(n-i for i in range(n) if s>>i&1))
    pre = [sum(1<<j for j,t in enumerate(U[:i]) if cheaper(t,s,n))
           for i,s in enumerate(U)]
    fam = [0]
    for i,p in enumerate(pre):
        fam += [v|(1<<i) for v in fam if v&p == p]
    base = tuple(1<<i for i in range(n))
    return [base + tuple(s for i,s in enumerate(U) if v>>i&1) for v in fam]

@lru_cache(None)
def prefix(j,D):
    # Bound L for the first j bits by subtracting a linear combination of
    # forbidden odd characters from sum_i X_i. Their correlation with the
    # projected f vanishes. The exact mean absolute residual suffices:
    # LP is only used to suggest rational coefficients.
    xs = range(1<<(j-1))
    L = np.array([j-2*x.bit_count() for x in xs],dtype=int)
    missing = [s for s in range(1<<j) if s.bit_count()%2 and s not in D]
    if not missing:
        return F(int(abs(L).sum()),len(L))
    H = np.array([[(-1)**((x&s).bit_count()) for s in missing] for x in xs],dtype=int)
    I = -np.eye(len(L))
    A = np.block([[H,I],[-H,I]])
    c = [0]*len(missing)+[1]*len(L)
    res = linprog(c,A_ub=A,b_ub=np.r_[L,-L],bounds=(None,None),method='highs')
    assert res.success
    v = [F(float(z)).limit_denominator(10000) for z in res.x[:len(missing)]]
    return sum(abs(int(y)-sum(int(h)*a for h,a in zip(row,v)))
               for y,row in zip(L,H))/len(L)

def prefix_certificate(D,n):
    # L(r) <= sum_j (r_j-r_{j+1}) h_j = b.r. A support distribution
    # on D may certify b even though b need not be an achievable profile.
    hs = [F(0)] + [prefix(j,tuple(sorted(s for s in D if s<1<<j))) for j in range(1,n+1)]
    b = tuple(y-x for x,y in zip(hs,hs[1:]))
    assert min(b)>=0
    mx = [s for s in D if not any(t!=s and s&t==s for t in D)]
    R = np.array([[(s>>i)&1 for i in range(n)] for s in mx],dtype=int)
    q = R.sum(axis=0)
    N = len(R)
    for it in range(101):
        e = sum(a*a*N/int(v) for a,v in zip(b,q))
        if e <= 1:
            return True,it,e,b
        q += R[np.argmax(R @ ((np.asarray(b,dtype=float)/q)**2))]
        N += 1
    return False,100,e,b

for n in range(3,8):
    Ds = ideals(n)
    print("n",n,"sorted odd ideals",len(Ds),flush=True)
    if n==7: break
    stats = Counter()
    unresolved = []
    for D in Ds:
        ok,it,e,b = prefix_certificate(D,n)
        stats[ok] += 1
        if not ok:
            maximal = tuple(s for s in D if not any(t!=s and cheaper(s,t,n) for t in D))
            unresolved.append((float(e),maximal,b))
    print("certified / not certified",dict(stats),
          "hardest examples",sorted(unresolved,reverse=True)[:5],flush=True)
```
