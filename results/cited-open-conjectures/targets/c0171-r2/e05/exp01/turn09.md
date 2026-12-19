```python
from math import comb, isqrt
from collections import Counter
import numpy as np

# Combine the verified Delta >= 16 exclusion with the leaf test on the
# deletion-reduced kernel. Cover ALL k at c <= C, and ALL c at k <= K.
C, K = 70, 180
M = 10**5
Q = M*M
co = 2*M-isqrt(2*Q)-1  # lower bound for M*(2-sqrt(2))

def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

def T(d):
    return isqrt(2*d*Q)-2*M

T3 = T(3)
w3 = inv(2)[0]-inv(3)[1]
rt2m1 = isqrt(2*Q)-M
TT = np.array([0]+[T(d) for d in range(1,K+10)], dtype=np.int64)
# floor(M*sqrt(q/v)); table indices cover every projected degree sum.
J = np.array([[isqrt(Q*q//v) if v else 0 for v in range(2049)]
              for q in range(513)], dtype=np.int64)
assert 2*K < 513 and 8*K < 2049

counts = Counter()
by_c = {}
by_k = {}
by_D = {}
first_rank = None
first_size = None
near = Counter()

for c in range(14,K+1):
    j = (1+isqrt(1+8*c))//2
    j += comb(j,2)<c
    e = c+j   # at least this many simple, direct cyclic edges
    rhs = (c+1)*Q
    for b in range(5,(c+1)*M//T3+1):
        if c>C and c+b-1>K:
            break
        if b+c-1>comb(b,2) or j>=b:
            continue
        pmax = b+((c+1)*M-b*T3)//rt2m1
        if c>C:
            pmax = min(pmax,K-b-c+1)
        pmin = max(0,b+2-2*c,36-(b+c-1))
        Dmax = min(c+4-b*T3//M,b-1+pmax)
        if pmin>pmax or Dmax<16:
            continue
        P,D = np.meshgrid(np.arange(pmin,pmax+1,dtype=np.int64),
                          np.arange(16,Dmax+1,dtype=np.int64),indexing="ij")
        X = P+2*c-2-b  # sum of excess above degree three
        ok = (D<=b-1+P)&(X>=D-3)&(X<=b*(D-3))
        P,D,X = P[ok],D[ok],X[ok]
        if not len(P):
            continue
        counts["feasible moment triples"] += len(P)
        full,rem = np.divmod(X,D-3)
        tm = full*TT[D]+(b-full)*T3+TT[3+rem]-T3
        q = np.minimum(P,b)
        v = np.minimum(q*D,3*q+X)
        assert np.max(q)<513 and np.max(v)<2049
        lp = co*(q*J[q,v]+(P-q)*inv(2)[0])
        # n-2rad >= max(p-2,Delta-2,p+Delta-5).
        cost = M*(tm+M*np.maximum(D-3,D-P)) + lp + 2*e*w3*w3
        keep = cost<rhs
        P,D,X,cost = P[keep],D[keep],X[keep],cost[keep]
        if not len(P):
            continue
        counts["reach cyclic incidence bound"] += len(P)

        # For a degree threshold h, at least H branches have degree >= h.
        # Let L=b-H. At most L*(h-1) cyclic stubs and binom(L,2) cyclic
        # edges can lie entirely on the low side (the former counts stubs).
        # Thus below, 'inc' bounds the number of high stubs from below
        # and 'both' bounds the number of high-high edges from below.
        # Writing w_d=1/sqrt(2)-1/sqrt(d)=w_3+u_d, lower-bound
        # w_d*w_f by w_3^2+w_3*(u_d+u_f)+min(u_d,u_f)^2, by layers.
        for h in range(4,int(D.max())+1):
            use = D>=h
            if not np.any(use):
                break
            cap = D[use]-h+1
            H = np.maximum(1,(3*b+X[use]-(h-1)*b+cap-1)//cap)
            L = b-H
            inc = np.maximum.reduce([2*e-L*(h-1), e-L*(L-1)//2, np.zeros_like(L)])
            both = np.maximum(0,e-L*(h-1))
            step = max(0,inv(h-1)[0]-inv(h)[1])
            usum = max(0,inv(3)[0]-inv(h-1)[1])+max(0,inv(3)[0]-inv(h)[1])
            cost[use] += 2*step*(w3*inc+usum*both)
        for p,d,lo in zip(P[cost<rhs],D[cost<rhs],cost[cost<rhs]):
            p,d,lo = int(p),int(d),int(lo)
            k = b+c+p-1
            counts["left by projection"] += 1
            by_c[c] = min(k,by_c.get(c,k))
            by_k[k] = min(c,by_k.get(k,c))
            by_D[d] = min(k,by_D.get(d,k))
            rankkey = (c,k,b,p,d,rhs-lo)
            sizekey = (k,c,b,p,d,rhs-lo)
            first_rank = min(first_rank,rankkey) if first_rank else rankkey
            first_size = min(first_size,sizekey) if first_size else sizekey
            if k<=K:
                near[k] += 1

print("covered: c<=70 at every k, or k<=180 at every c; Delta>=16")
print("counts:",dict(counts))
print("first rank projection (c,k,b,p,Delta,upper slack times Q):",first_rank)
print("first size projection (k,c,b,p,Delta,upper slack times Q):",first_size)
print("first 8 nonempty k, projected triples:",sorted(near.items())[:8])
print("lower k by Delta for Delta 16..25 (None means outside projection):",
      [(d,by_D.get(d)) for d in range(16,26)])
```
