```python
from itertools import product, combinations_with_replacement
from math import comb, prod, isqrt
from collections import Counter
import random

# Relax the weak marginal's axes, not the preparations: use singular
# semiaxes (sqrt(q),sqrt(1-q),sqrt(1-q)), 1/2 <= q <= 1.
# Fix only the absolute longitudinal projections a_g/D. Independent
# sign flips of entire blocks preserve the expectation. All transverse
# azimuths, including unequal, noncoplanar choices, remain unrestricted.
D = 1024
grid = list(range(0,D+1,128)) + [D-(1<<j) for j in (6,5,4,2,0)]
grid = sorted(set(grid))
Q = 1 << 22
rng = random.Random(26112753)

def cert(m, ids, K, W, T, beta_num, beta_den):
    a = [grid[j] for j in ids]
    B = sum(v*(D*D-u*u) for v,u in zip(m,a))
    hist = Counter()
    for k,w in K:
        hist[abs(sum(i*j for i,j in zip(a,k)))] += w
    hist = sorted(hist.items())
    E = sum(x*w for x,w in hist)
    assert E <= T
    if not B:
        return "axial",0,None
    # In D-scaled units let X=|sum k_g a_g|. The transverse squared
    # displacement Y has mean (1-q)B. Drop every other constraint on Y.
    # For L=sqrt(q)*h, sqrt(q*X^2+Y) <=
    # sqrt(q)*(X+(h-X)_+^2/(2h)) + Y/(2*sqrt(q)*h).
    # At fixed h the upper bound is convex in sqrt(q); checking both
    # endpoints is sufficient for the entire interval.
    def water(j,d):
        # Optimal h solves sum w*(h^2-X^2)_+ = W*B*(d-j)/j.
        sw = sx = 0
        for pos,(x,w) in enumerate(hist):
            sw += w
            sx += w*x*x
            N = j*sx + W*B*(d-j)
            if pos+1==len(hist) or N <= j*sw*hist[pos+1][0]**2:
                return max(1,isqrt((Q*Q*N)//(j*sw)))
    def upper_data(H):
        return 2*H*Q*E + sum(w*max(0,H-Q*x)**2 for x,w in hist)
    def fits(H,A,j,d):
        N = j*A + (d-j)*W*B*Q*Q
        return N*N <= 4*H*H*Q*Q*T*T*j*d
    def moment(j,d):
        N = j*(sum(m)*D*D-B)+(d-j)*B
        return N*beta_den**2 <= d*(D*beta_num)**2
    stack=[(1,2,2,0)]
    depth=0
    while stack:
        l,r,d,dep=stack.pop()
        depth=max(depth,dep)
        if moment(l,d) and moment(r,d):
            continue
        j,dd=l+r,2*d
        H=water(j,dd)
        A=upper_data(H)
        if fits(H,A,l,d) and fits(H,A,r,d):
            continue
        # A lower bound on the RELAXED maximum: water-fill to H/Q
        # rounded down. Never classify this as an actual RAC violation.
        L=sum(w*max(Q*x,H) for x,w in hist)
        if j*L*L > dd*(Q*T)**2 and H>1:
            return "relaxation_loose",depth,(j,dd)
        # When q=1 attains beta, h=min X gives zero endpoint slack.
        if r==d and hist[0][0]:
            h=Q*hist[0][0]
            A=upper_data(h)
            if fits(h,A,l,d) and fits(h,A,r,d):
                continue
        if dep>=32:
            return "precision_limit",depth,(j,dd)
        stack.extend([(2*l,j,dd,dep+1),(j,2*r,dd,dep+1)])
    return "all_q_all_azimuths_excluded",depth,None

for m in [(1,1,1,1),(2,1,1,1),(3,1,1,1),(2,2,1,1),
          (2,2,2,2),(5,1,1,1),(7,3,1,1),(13,1,1,1),(31,1,1,1)]:
    n=sum(m); W=1<<n
    bn=n*comb(n-1,(n-1)//2); bd=1<<(n-1)
    T=W*D*bn//bd
    K=[]
    for z in product(*(range(v+1) for v in m)):
        k=tuple(2*i-v for i,v in zip(z,m))
        if k<tuple(-i for i in k): continue
        K.append((k,prod(comb(v,i) for i,v in zip(z,m))*(2 if any(k) else 1)))
    assert sum(w for k,w in K)==W
    G=len(grid)
    if n==4:
        tuples=list(combinations_with_replacement(range(G),4))
    else:
        tuples=sorted({tuple(rng.randrange(G) for _ in m) for _ in range(500)}
                      | {(G-1,G-1,i,j) for i in range(G) for j in range(G)}
                      | {(i,i,i,j) for i in range(G) for j in range(G)})
    count=Counter(); worstdep=0; samples=[]
    for ids in tuples:
        key,dep,why=cert(m,ids,K,W,T,bn,bd)
        count[key]+=1; worstdep=max(dep,worstdep)
        if why and len(samples)<3:
            samples.append(([grid[i] for i in ids],why))
    print("blocks",m,"polar numerators over",D,grid if n==4 else "same",
          "counts",dict(count),"max depth",worstdep,"inconclusive examples",samples,flush=True)
```
