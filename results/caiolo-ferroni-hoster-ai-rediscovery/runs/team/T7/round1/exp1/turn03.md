```python
from functools import cache
from itertools import combinations, permutations
from math import comb

@cache
def refined(r):
    # p[k]: length r-1, first letter of zero-based rank k, stable descents.
    d = (r-1)//2
    p = [[0]*(d+1) for _ in range(r-1)]
    for w in permutations(range(r-1)):
        mask = sum((a>b)<<i for i,(a,b) in enumerate(zip(w,w[1:])))
        if not (mask & (mask<<1)):
            p[w[0]][mask.bit_count()] += 1
    return tuple(map(tuple,p))

def mix(r,weights):
    return tuple(sum(a*b for a,b in zip(weights,col)) for col in zip(*refined(r)))

def expand(r,g):
    H = [0]*r
    for i,a in enumerate(g):
        for j in range(r-2*i):
            H[i+j] += a*comb(r-1-2*i,j)
    return tuple(H)

@cache
def euler(j):
    if j <= 1:
        return (1,)
    p = euler(j-1)
    return tuple(((k+1)*p[k] if k<len(p) else 0) +
                 ((j-k)*p[k-1] if k else 0) for k in range(j))

def uniform(r,s):
    H = [comb(s-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        for i in range(1,r-j):
            for k,a in enumerate(euler(j)):
                H[i+k] += a*comb(s,j)*comb(s-j-1,r-j-1)
    return tuple(H)

def W(r,s):
    return tuple(comb(s,r-1)-comb(s-k-1,r-k-2) for k in range(r-1))

def direct(r,n,h,m):
    E = frozenset(range(n))
    B = frozenset(range(h))
    eligible = [frozenset(c) for c in combinations(range(n),r)
                if c[-2]>=h and sum(c)%n==0]
    large = [B] + eligible[:m]
    covered = {f for H in large for f in combinations(sorted(H),r-1)}
    hypers = large + [frozenset(f) for f in combinations(range(n),r-1)
                      if f not in covered]
    assert sum(comb(len(H),r-1) for H in hypers)==comb(n,r-1)
    weights = [0]*(r-1)
    for H in hypers:
        a = min(E-H)
        for f in combinations(sorted(H),r-2):
            b = min(H.difference(f))
            if a<b:
                weights[sum(x<b for x in f)] += 1
    return tuple(weights)

for r in range(5,9):
    for s in range(r,25):
        assert expand(r,mix(r,W(r,s))) == uniform(r,s)
    smallest = None
    for n in range(r+2,25):
        for h in range(r,n-1):
            # r times each mixture weight at the real packing bound,
            # m = (binom(n,r-1)-binom(h,r-1))/r.
            budget = comb(n,r-1)-comb(h,r-1)
            for k,(a,b,c) in enumerate(zip(W(r,n),W(r,h),W(r,r))):
                val = r*(a-b)-budget*c
                smallest = min(smallest,(val,n,h,k)) if smallest else (val,n,h,k)
    assert smallest[0]>0
    print("r",r,"min r*weight at packing bound (value,n,h,k)",smallest)
    n,h = r+4,r+1
    M = sum(c[-2]>=h and sum(c)%n==0 for c in combinations(range(n),r))
    for m in sorted({0,M//2,M}):
        w = direct(r,n,h,m)
        assert w == tuple(a-b-m*c for a,b,c in zip(W(r,n),W(r,h),W(r,r)))
        g = mix(r,w)
        H = expand(r,g)
        assert H == tuple(a-b-m*c for a,b,c in
                          zip(uniform(r,n),uniform(r,h),uniform(r,r)))
        if m==M:
            print("flag check (r,n,h,m)",(r,n,h,m),"weights",w,
                  "gamma",g,"H ascending",H)
```
