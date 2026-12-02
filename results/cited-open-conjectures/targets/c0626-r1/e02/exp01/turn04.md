```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, gcd
import numpy as np

# Two unrestricted relations, with n-1 copies at each of S=r+2 sites.
# V is an S-by-2 matrix over Z/n. The short group is (Z/n)^S / im(V);
# the short sites are the images of the coordinate vectors. Add F copies
# of (0,1) in the cyclic coordinate. Every nonempty relation c forces
# precisely the multiplicities (V c mod n). Site tags y_i are arbitrary.
for n in (3,4,5):
    m, M, S = 2*n-1, n*(2*n-1), 2*n+3
    F, L = M-2*(n-1), 2*M-1
    assert F+S*(n-1)==L
    C = list(product(range(n),repeat=2))[1:]
    if n==5:
        dirs = [(1,i) for i in range(5)]+[(0,1)]
        blocks = [[(j*x%n,j*y%n) for j in (1,-1,2,-2)] for x,y in dirs]
    else:
        blocks = [[v] for v in C]
    # H_v=sum of mod-m tags at sites with row v. For n=5 the columns
    # at v,-v,2v,-2v satisfy A_v+A_-v=A_2v+A_-2v; drop the last.
    keep = [v for B in blocks for v in (B[:3] if n==5 else B)]
    A = np.array([[(i*x+j*y)%n for x,y in keep] for i,j in C],dtype=int)
    E = np.eye(len(C),dtype=int)
    R = A.copy()
    for j in range(len(keep)):
        i = next(i for i in range(j,len(C)) if gcd(int(R[i,j]),m)==1)
        R[[i,j]], E[[i,j]] = R[[j,i]], E[[j,i]]
        t = pow(int(R[j,j]),-1,m)
        R[j], E[j] = R[j]*t%m, E[j]*t%m
        col = R[:,j].copy()
        col[j] = 0
        R, E = (R-col[:,None]*R[j])%m, (E-col[:,None]*E[j])%m
    left = E[:len(keep)]
    assert np.array_equal(left@A%m,np.eye(len(keep),dtype=int))

    inf = 1000
    def merge(P,Q):
        return tuple(min(P[i]+Q[k-i] for i in range(k+1)) for k in range(S+1))

    @lru_cache(None)
    def block_cost(H,s):
        # Least number of sites missing the selected mod-m tag s, indexed
        # by total sites used. Concentrate each aggregate discrepancy in
        # one tag. The row zero is free padding and is accounted for later.
        P = (0,)+(inf,)*S
        for h in H:
            Q = tuple(inf if k==0 and h else int(k*s%m!=h) for k in range(S+1))
            P = merge(P,Q)
        return P

    for e in ([0,1,2] if n==4 else [0,1]):
        # Up to change of relation basis the mod-n tag functional is (e,0).
        # A nonempty prefiller sum must be between 1 and M-F-1 inclusive.
        allowed = [[z for z in range(1,M-F) if z%n==e*i%n] for i,j in C]
        admissible = profiles = aggregates = 0
        peak = {s:-1 for s in range(1,m) if gcd(s,m)==1}
        for z in product(*allowed):
            y = left@z%m
            if tuple(A@y%m)!=z:
                continue
            if n==5:
                options = [[((a-t)%m,(b-t)%m,(c+t)%m,t) for t in range(m)]
                           for a,b,c in y.reshape(-1,3).tolist()]
            else:
                options = [[(int(h),)] for h in y]
            sizes = Counter({0:1})
            for opts in options:
                B = Counter(sum(h!=0 for h in H) for H in opts)
                new = Counter()
                for k,ct in sizes.items():
                    for j,ways in B.items():
                        if k+j<=S:
                            new[k+j] += ct*ways
                sizes = new
            if not sizes:
                continue
            # Every surviving mandatory support spans: otherwise a nonzero
            # c annihilates it, giving z_c=0 mod m despite 1<=z_c<m.
            admissible += 1
            aggregates += sum(sizes.values())
            profiles += sum(ct*comb(S-k+n*n-1,n*n-1) for k,ct in sizes.items())
            for s in peak:
                P = (0,)+(inf,)*S
                for opts in options:
                    B = tuple(map(min,zip(*(block_cost(tuple(sorted(H)),s) for H in opts))))
                    P = merge(P,B)
                deficit = min(P)
                peak[s] = max(peak[s], (S-deficit)*(n-1)+F*int(s==1))
        print("n,e",n,e,"feasible residue tables",admissible,
              "aggregate vectors",aggregates,"(aggregate,row multiset) profiles",profiles,
              "exact mod-m maxima by unit tag",peak,"required",L,flush=True)
```
