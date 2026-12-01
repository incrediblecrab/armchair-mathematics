```python
from math import comb, prod
from collections import Counter

def gamma(r, n, h, m):
    L = comb(n, r-1) - comb(h, r-1) - r*m
    topbit = 1 << (r-2)
    full = 2*topbit - 1
    f = []
    for mask in range(full+1):
        ranks = [j for j in range(1, r-1) if mask & (1 << (j-1))]
        j = ranks[-1] if ranks else 0
        count = (comb(h,j) + m*comb(r,j) + L*comb(r-1,j)
                 if mask & topbit else comb(n,j))
        f.append(count * prod(comb(v,u) for u,v in zip(ranks, ranks[1:])))
    beta = f.copy()
    for i in range(r-1):
        bit = 1 << i
        for mask in range(full+1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0,0,0]
    for s in range(topbit):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return tuple(g)

def chow(r, g):
    return tuple(sum(c*comb(r-1-2*i,k-i) for i,c in enumerate(g)
                     if 0 <= k-i <= r-1-2*i) for k in range(r))

def uniform_check(r,n):
    # Independent coefficient formula, Proposition 6.9.
    A = [[1]]
    for j in range(1,r-1):
        prev = A[-1] + [0]
        A.append([(k+1)*prev[k] + ((j-k)*prev[k-1] if k else 0)
                  for k in range(j)])
    H = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for k,c in enumerate(A[j]):
            for d in range(1,r-j):
                H[k+d] += w*c
    assert tuple(H) == chow(r,gamma(r,n,r-1,0))

def disc(g):
    a,b,c = g
    return b*b - 4*a*c

for r in (5,6):
    for n in (r,r+2,60):
        uniform_check(r,n)
    totals = Counter()
    best = certified_best = None
    sepmax = None
    slopes = set()
    for n in range(r+2,61):
        for h in range(r+1,n):
            free = comb(n,r-1) - comb(h,r-1)
            K = free//r
            N = comb(n,r) - comb(h,r) - (n-h)*comb(h,r-1)
            G = (N+n-1)//n
            assert 0 <= G <= K
            base = gamma(r,n,h,0)
            step = tuple(y-x for x,y in zip(base,gamma(r,n,h,1)))
            slopes.add(step)
            def at(m):
                return tuple(x+m*y for x,y in zip(base,step))
            assert at(K) == gamma(r,n,h,K)
            A = disc(step)
            B = disc(at(1)) - disc(base) - A
            def minimum(limit):
                ms = {0,limit}
                if A > 0:
                    v = (-B)//(2*A)
                    ms.update(i for i in (v,v+1) if 0 <= i <= limit)
                d,m = min((disc(at(i)),i) for i in ms)
                return (d,n,h,m,at(m),free-r*m,G)
            row, crow = minimum(K), minimum(G)
            best = row if best is None else min(best,row)
            certified_best = crow if certified_best is None else min(certified_best,crow)
            totals['pairs'] += 1
            totals['formal inventories'] += K+1
            totals['guaranteed inventories'] += G+1
            totals['negative-min pairs'] += row[0] < 0
            totals['zero-min pairs'] += row[0] == 0
            totals['min at upper endpoint'] += row[3] == K
            totals['strictly decreasing D'] += max(A+B,A*(2*K-1)+B) < 0
            for m in {0,K}:
                a,b,c = at(m)
                val = 16*a - 4*b + c
                if sepmax is None or val > sepmax[0]:
                    sepmax = (val,n,h,m)
    print("rank",r,dict(totals))
    print("gamma slope",slopes)
    print("minima: (D,n,h,m,gamma,L,guaranteed upper bound)")
    print("formal",best,"H ascending",chow(r,best[4]))
    print("guaranteed",certified_best,"H ascending",chow(r,certified_best[4]))
    print("maximum 16*g(-1/4) over formal inventories",sepmax)
```
