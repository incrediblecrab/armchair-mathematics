```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

# Vary ALL five axis caps and all three positive caps in [0,q-1].
# Search first for certificates using multiples of s=q/3 for the defect
# counts and axis imbalances. Neutral axis pairs are NOT restricted to blocks.
triples = list(product(range(3), repeat=3))
tails = list(product(range(3), repeat=4))
V = np.array([(1,)+w for w in tails], dtype=int)
W = np.stack([np.roll(V,j,axis=1) for j in range(3)],axis=1)
res = (-np.einsum("tj,vji->tvi",np.array(triples),W)) % 3
u = (res != 0).astype(int)
near = u.sum(axis=2)
C = np.array([sum(t) for t in triples])[:,None]
INF = 100
tables = {}
for a in product(range(3), repeat=5):
    caps = np.array(a)
    feasible = (u <= caps).all(axis=2)
    flip = ((u==1) & (caps==2)).any(axis=2)
    odd = (15-C-near) % 2
    D = near+odd
    feasible &= ((odd==0) | flip) & (D+C<=15)
    # Minimum D-C available under each vector of three defect caps.
    best = np.where(feasible,D-C,INF).reshape(3,3,3,81)
    for axis in (0,1,2):
        best = np.minimum.accumulate(best,axis=axis)
    tables[a] = best.reshape(27,81)

@lru_cache(None)
def ways(s,d,z):
    if not 0 <= z <= d*(s-1):
        return 0
    return sum((-1)**j*comb(d,j)*comb(z-j*s+d-1,d-1)
               for j in range(min(d,z//s)+1))

def sweep(q):
    s = q//3
    L = 5*q
    N = 2*L-5
    @lru_cache(None)
    def weight(A,B,h):
        # Write m_i=s*a_i+e_i, P_j=s*b_j+f_j. Count ordered profiles
        # of total length N for which 2*sum(m_i) >= L+s*h.
        lo = max(s*A,(N-s*B-3*(s-1)+1)//2, (L+s*h+1)//2)
        hi = min(s*A+5*(s-1),(N-s*B)//2)
        return sum(ways(s,5,M-s*A)*ways(s,3,N-2*M-s*B)
                   for M in range(lo,hi+1))

    profiles = certified = allv = 0
    by_thin = Counter()
    for a,tab in tables.items():
        A = sum(a)
        for bi,b in enumerate(triples):
            B = sum(b)
            n = weight(A,B,-100)
            if not n:
                continue
            profiles += n
            hist = Counter(map(int,tab[bi]))
            cnt = sum(mult*weight(A,B,h) for h,mult in hist.items())
            certified += cnt
            allv += weight(A,B,max(hist))
            by_thin[a.count(0)] += 81*n-cnt
    # Check the profile denominator independently, without floor cells.
    direct = sum(ways(q,5,M)*ways(q,3,N-2*M) for M in range(5*q+1))
    assert profiles == direct
    print("q",q,"ordered (m,P) profiles",profiles,
          "profiles certified for EVERY v",allv,
          "certified (profile, v mod 3) pairs",certified,"/",81*profiles,
          "unresolved pairs by number of m_i<q/3",sorted(by_thin.items()),
          flush=True)

for q in (9,27,81,243):
    sweep(q)
```
