```python
from collections import Counter
from functools import lru_cache
from math import comb, isqrt
import numpy as np

# Refine the first surviving kernel sizes. Keep the entire degree profile
# implicitly: H_h is the number of branches of degree at least h.
# No floating-point comparisons or graph-isomorphism assumptions.
M = 10**5
Q = M*M
INF = 10**17
K = 78

def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

T = [0]+[isqrt(2*d*Q)-2*M for d in range(1,2*K+1)]
L = [0]+[inv(d)[0] for d in range(1,2*K+1)]
w = [0]+[inv(2)[0]-inv(d)[1] for d in range(1,2*K+1)]
leaf = 2*M-isqrt(2*Q)-1
assert all(M*(T[h]-T[h-1]) >= leaf*(L[h-1]-L[h]) for h in range(4,K+1))

@lru_cache(None)
def grid(b,X):
    t = np.arange(b+1,dtype=np.int64)[:,None]
    z = np.arange(X+1,dtype=np.int64)[None,:]
    return t,z,np.maximum(0,z-t)

def test(k,b,p,c,D,j):
    total = 2*k-p
    X = total-3*b
    q = min(b,p)
    e = c+j
    B = b-1-j  # upper bound on the number of branch-to-branch bridges
    rhs = (c+1)*Q
    star = max(D-p,D-3)*Q

    full,rem = divmod(X,D-3)
    tm = full*T[D]+(b-full)*T[3]+T[3+rem]-T[3]
    # The top q degrees have sum <= k+binom(q,2): only their internal
    # edges can be counted twice, because the kernel is now simple.
    top = min(q*D,3*q+X,k+q*(q-1)//2,q*(b-1)+p)
    il = isqrt(Q*q//top) if q else 0
    cheap = M*tm+leaf*(q*il+(p-q)*L[2])+star+2*e*w[3]**2
    if cheap >= rhs:
        return "moment",None

    base = (M*b*T[3]+leaf*(q*L[3]+(p-q)*L[2])+star+2*e*w[3]**2)
    t,z,idx = grid(b,X)
    low = b-t
    dp = np.full((b+1,X+1),INF,dtype=np.int64)
    dp[0,0] = base
    for h in range(D,3,-1):
        # Descending through h: previous H_(h+1) <= t=H_h, and z is
        # sum_{i>=h} H_i. Thus high-side degree sum is (h-1)*t+z.
        prev = np.take_along_axis(np.minimum.accumulate(dp,axis=0),idx,axis=1)
        highsum = (h-1)*t+z
        lowsum = total-highsum
        ok = ((t>=1)&(z>=t)&(prev<rhs)&(lowsum>=3*low)&(lowsum<=(h-1)*low)
              &(highsum<=t*(b-1)+p)
              &(highsum<=t*(t-1)+np.minimum(lowsum,low*np.minimum(t,h-1))+p))

        # Of the high-side stubs, at most p belong to pendant chains.
        # Branch bridges use at most B+min(B,t-1) more: those with both
        # endpoints high form a forest. Every remaining stub is cyclic.
        inc = np.maximum(0,np.maximum(2*e-lowsum,
                         np.maximum(e-low*(low-1)//2,
                                    highsum-p-B-np.minimum(B,t-1))))
        both = np.maximum(0,np.maximum(e-lowsum,(inc-t*low+1)//2))

        # For u_i=w_i-w_3 >= 0 use u_i*u_j >= min(u_i,u_j)^2.
        # Layer summation counts high incidences and high-high edges.
        dw = w[h]-w[h-1]
        step = (M*(T[h]-T[h-1])*t
                +leaf*(L[h]-L[h-1])*np.minimum(q,t)
                +2*dw*(w[3]*inc+(w[h]+w[h-1]-2*w[3])*both))
        dp = np.where(ok,prev+step,INF)
        if dp.min() >= rhs:
            return "degree layers",None
    best = int(dp[:,X].min())
    return ("projected",rhs-best) if best<rhs else ("degree layers",None)

first = None
for k in range(60,K+1):
    counts = Counter()
    best = None
    for b in range(5,2*k//3+1):
        for p in range(max(0,k-comb(b,2)),k-b-39):
            c = k-b-p+1
            assert c>=41
            j = (1+isqrt(1+8*c))//2
            j += comb(j,2)<c
            if j>=b:
                continue
            X = 2*k-p-3*b
            for D in range(max(16,3+(X+b-1)//b),min(3+X,b-1+p)+1):
                status,slack = test(k,b,p,c,D,j)
                counts[status] += 1
                if slack is not None:
                    key = (slack,b,p,c,D)
                    best = max(best,key) if best else key
                    if first is None:
                        first = (k,b,p,c,D,slack)
    print("k",k,dict(counts),"largest surviving upper slack times Q, b,p,c,D:",
          best,flush=True)
print("first projected tuple (k,b,p,c,D,upper slack times Q):",first)
print("scale Q =",Q,"; a projected tuple is not a graph or a violation")
```
