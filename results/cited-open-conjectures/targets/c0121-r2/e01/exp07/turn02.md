```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np

@lru_cache(None)
def half(l, nB, K, kB):
    # Set c=1 or f=1; total degree -l-K recovers the omitted exponent.
    H = defaultdict(lambda: [0]*(K+1))
    for u in range(K-kB+1):
        for v in range(kB+1):
            w = comb(K-kB,u)*comb(kB,v)
            for s in range(l+1):
                N = l-s+nB-v
                for t in range(u+1):
                    j = s+t-l-nB+v
                    m = w*comb(l,s)*comb(u,t)
                    for k in range(N+1):
                        H[k-l-u,j][u+v] += m*comb(N,k)
    return dict(H)

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,k-1):
                yield (i,)+tail

stats = defaultdict(Counter)
first_weaker_than_binomial = None

def check(l,r,x,y,h,diag,K):
    global first_weaker_than_binomial
    D = x+y+h
    B = int(diag == 38)
    nL,nR = x+B*h,y+B*h
    A = Counter()
    for i in range(min(K,x)+1):
        for j in range(min(K-i,y)+1):
            k = K-i-j
            if k<=h:
                A[i+B*k,j+B*k] += comb(x,i)*comb(y,j)*comb(h,k)
    assert sum(A.values()) == comb(D,K)
    LH = {i:half(l,nL,K,i) for i,j in A}
    RH = {j:half(r,nR,K,j) for i,j in A}
    lk = sorted(set().union(*(p.keys() for p in LH.values())))
    rk = sorted(set().union(*(p.keys() for p in RH.values())))
    zero = (0,)*(K+1)
    def dense(H, keys):
        return {i:np.array([p.get(t,zero) for t in keys],dtype=np.int64).T
                for i,p in H.items()}
    L,R = dense(LH,lk),dense(RH,rk)
    # This bounds every intermediate entry in the positive expansion.
    assert 3**(l+r)*13**D < 2**63
    S = np.zeros((2*K+1,len(lk),len(rk)),dtype=np.int64)
    for (i,j),w in A.items():
        P,Q = w*L[i],R[j]
        for u in range(K+1):
            if P[u].any():
                for v in range(K+1):
                    if Q[v].any():
                        S[u+v] += P[u,:,None]*Q[v,None,:]
    # Independent evaluation at a=b=c=d=e=f=z=1, keeping K fixed.
    expected = 3**(l+r+2*K)*sum(w*2**(nL+nR-i-j) for (i,j),w in A.items())
    assert int(S.sum()) == expected
    st = stats[K]
    st["cases"] += 1
    st["nonzero slices"] += int(np.any(S,axis=0).sum())
    if not K:
        return
    def witness(t,I,J):
        i,j = lk[I]
        m,n = rk[J]
        return dict(powers_13_68_36_18_diag=(l,r,x,y,h),diag=diag,K=K,
                    fixed_abcdef=(i,j,-l-K-i-j,m,n,-r-K-m-n),
                    q=t-D,first_q=-D,coefficients=S[:,I,J].tolist())
    # Examine the summed slices, including all zeros between occupied indices.
    down = np.zeros(S.shape[1:],dtype=bool)
    for t in range(2*K):
        bad = down & (S[t+1]>S[t])
        if bad.any():
            I,J = np.argwhere(bad)[0]
            print("UNIMODALITY FAILURE",witness(t,I,J),flush=True)
            raise SystemExit
        down |= S[t+1]<S[t]
    # Bound even the optional binomial-scaled comparisons before using int64.
    assert int(S.max())**2*(K+1)**2 < 2**63
    for t in range(1,2*K):
        a,b,c = S[t-1:t+2]
        ac,bb = a*c,b*b
        st["positive-neighbor inequalities"] += int(np.count_nonzero(ac))
        bad = bb<ac
        if bad.any():
            I,J = np.argwhere(bad)[0]
            print("LOG-CONCAVITY FAILURE",witness(t,I,J),flush=True)
            raise SystemExit
        # Diagnostic: does the observed margin even meet that of binom(2K,t)?
        weak = bb*(t*(2*K-t)) < ac*((t+1)*(2*K-t+1))
        st["below binomial margin"] += int(np.count_nonzero(weak))
        if weak.any() and first_weaker_than_binomial is None:
            I,J = np.argwhere(weak)[0]
            first_weaker_than_binomial = witness(t,I,J)

start = monotonic()
monomials = 0
for degree in range(9):
    for l,r,x,y,h in compositions(degree,5):
        for diag in ((16,38) if h else (16,)):
            for K in range(x+y+h+1):
                check(l,r,x,y,h,diag,K)
            monomials += 1
    print("completed degree",degree,"cumulative monomials",monomials,
          "elapsed seconds",round(monotonic()-start,1),flush=True)
for K,st in sorted(stats.items()):
    print("K",K,dict(st))
print("first slice below binomial margin:",first_weaker_than_binomial)
```
