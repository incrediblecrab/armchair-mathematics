```python
from math import isqrt
from functools import lru_cache
import numpy as np

# Degree-profile search for signed lifts, without any restriction on subdivision
# lengths, signing, or which sheets receive private leaves. All bounds are integer.
Q = 10**12
XMAX = 118                       # X = 2*b-2, base rank b <= 60
BAD = -10**18

@lru_cache(None)
def unit(p):
    z = isqrt(Q*Q//p)
    return z, z + (z*z*p != Q*Q)

def a(d,e):
    D = d+e
    return (Q*d*(D+2)+2*D-1)//(2*D) - 2*d*unit(2*D)[0]

def leaf(M):
    return unit(M+1)[0]-unit(8*(M+1))[1]

# New rank certificate: an induced path on 2r-1 vertices in the bare lift
# (paper, proof of Theorem 9) leaves 2(h-r)+1 vertices outside. Deleting
# them removes at most M edges each and leaves a tree. Therefore
# X+j+1 = cycle rank of lift <= (M-1)*(2(h-r)+1).
#
# Also h-r >= M-2 by the two-star tree bound from turn 2, whether the
# maximum degree M comes from a base M-star or from a runged (M-1)-star.
# This last bound survives a SINGLE leaf: if a max vertex is a runged
# (M-1)-star, both copies can reach everything within ecc_base(v)+1;
# choose the copy reaching the leaf support along a shortest base path.
# ecc_base(v) <= h-deg_base(v). Otherwise apply turn 2's singleton bound.

def bounds(X,j,M,A):
    B = np.maximum(np.maximum(M-2, (j-1)//2),
                   (X+j+2-M+2*(M-1)-1)//(2*(M-1)))
    lam = leaf(M)
    return (B*Q-A, np.maximum(M-2,B-1)*Q+lam-A, (B-1)*Q+2*lam-A)

first_fail = [None]*3
per_M = {}
per_b = {}
counts = [0]*3
cells = 0

for M in range(3,XMAX+4):
    # At j >= XMAX+2*M+3, the rung-count bound controls B. At most XMAX
    # rungs are on branched base vertices. Removing two degree-2 rungs
    # preserves M here, drops B by 1, and drops A by only 2*a(2,1)<Q.
    # Thus the tail cannot worsen the minimum in either parity.
    J = XMAX+2*M+5
    dp = np.full((XMAX+1,J+1),BAD,dtype=np.int64)
    js = np.arange(J+1,dtype=np.int64)
    dp[0] = js*a(2,1)
    for d in range(3,min(M,XMAX+2)+1):
        x = d-2
        for e in range(min(1,M-d)+1):
            w = a(d,e)
            for v in range(x,XMAX+1):
                dest = dp[v,e:]
                np.maximum(dest,dp[v-x,:J+1-e]+w,out=dest)

    # Designate one actual max-degree vertex, not merely an upper bound M.
    exact = np.full_like(dp,BAD)
    for d,e in ((M,0),(M-1,1)):
        x = d-2
        if x <= XMAX:
            dest = exact[x:,e:]
            np.maximum(dest,dp[:XMAX+1-x,:J+1-e]+a(d,e),out=dest)

    per_M[M] = [None]*3
    for X in range(2,XMAX+1,2):
        ok = exact[X] >= 0
        if not ok.any():
            continue
        j = js[ok]
        vals = bounds(X,j,M,exact[X,ok])
        b = X//2+1
        cells += len(j)
        best = per_b.setdefault(b,[None]*3)
        for k,v in enumerate(vals):
            i = int(v.argmin())
            witness = (int(v[i]),b,M,int(j[i]))
            if per_M[M][k] is None or witness < per_M[M][k]:
                per_M[M][k] = witness
            if best[k] is None or witness < best[k]:
                best[k] = witness
            counts[k] += int((v<0).sum())
            if v[i]<0 and (first_fail[k] is None or b<first_fail[k][1]
                           or (b==first_fail[k][1] and witness<first_fail[k])):
                first_fail[k] = witness

print("Cells (rank, attained max degree, rung count), including finite parity tails:",cells)
print("Negative LOWER BOUNDS, NOT hits; bare / one leaf / >=2 supports:",counts)
print("First unresolved by rank; tuple=(scaled lower margin,b,M,j):",first_fail)
for b in (6,7,10,11,12,15,20,25,30,40,50,60):
    print("b",b,"weakest bounds",per_b[b])
for M in range(3,11):
    print("M",M,"weakest bounds through b=60",per_M[M])

# Infinite-rank check at M<=5. For D=d+e, a_exact(d,e)/(D-2)
# <= 1/2-2/(sqrt(2*M)+2), since d<=D. The last expression also equals
# M*(1/sqrt(2)-1/sqrt(M))^2/(M-2). Thus scaled A <= slope*(X+j).
# h-r >= (X+j+2-M)/(2*(M-1)). Use the weakest leaf-radius bound B-1,
# ignoring the positive leaf cost: positive slope + positive intercept at
# X+j=120 implies all b>=61 safe for every leaf category.
for M in (3,4,5):
    slope = (a(M,0)+M-3)//(M-2)
    den = 2*(M-1)
    growth = Q-den*slope
    start = growth*120+(2-M-den)*Q
    print("M",M,"large-rank certificate (growth,scaled start numerator,denominator)",
          (growth,start,den),"entire range settled",
          growth>0 and start>=0 and min(z[0] for z in per_M[M])>=0)
assert 2*a(2,1)<Q
```
