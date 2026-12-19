```python
from itertools import combinations_with_replacement
from functools import cache
from collections import Counter

p = 17

@cache
def shapes(n, cap):
    if n == 0:
        return ((),)
    return tuple((h,) + tail for h in range(1, min(n, cap) + 1)
                 for tail in shapes(n - h, h))

@cache
def ratio_lb(m, n):
    # Kneser's bound for |Y/X| in the cyclic group of order 16.
    return min(d * ((m+d-1)//d + (n+d-1)//d - 1) for d in (1,2,4,8,16))

@cache
def pair_lb(X, Y, other_k):
    # At depth t count distinct ratios whose maximum chord cost is >= t.
    nx = [sum(x >= a for x in X) for a in range(1, X[0]+1)]
    ny = [sum(y >= b for y in Y) for b in range(1, Y[0]+1)]
    cost = 0
    for t in range(1, X[0]+Y[0]):
        need = max(ratio_lb(m,n) for a,m in enumerate(nx,1)
                   for b,n in enumerate(ny,1) if a+b-1 >= t)
        cost += max(0, need - sum(k >= t for k in other_k))
    return cost

def tight_cap(r):
    # The affine stabilizer fixes the mean of A. Its orbits away from the
    # mean have full size h, so h divides 16 and r or r-1.
    return max(h for h in (1,2,4,8,16) if r % h == 0 or (r-1) % h == 0)

def run(r, K):
    s, e = len(K), 16-sum(K)
    N = 17-r
    choices = []
    for k in K:
        cap = min(r, k-r+1)
        ns = min(N-s+1, 16-r-k, e+(s-2)*cap,
                 tight_cap(r) if k == r else N)
        choices.append([(n,X) for n in range(1,ns+1) for X in shapes(n,cap)
                        if n <= e+sum(X[:s-2])])
    totals = [0,0]
    survivors = []
    def walk(i, rem, selected):
        if i == s:
            if rem: return
            totals[0] += 1
            X = [x for _,x in selected]
            if any(pair_lb(X[a],X[b],tuple(K[j] for j in range(s) if j not in (a,b))) > e
                   for a in range(s) for b in range(a+1,s)):
                return
            totals[1] += 1
            survivors.append(tuple(X))
            return
        for opt in choices[i]:
            if opt[0] > rem-(s-i-1): continue
            if i and K[i] == K[i-1] and opt < selected[-1]: continue
            walk(i+1,rem-opt[0],selected+[opt])
    walk(0,N,[])
    return totals,survivors

all_counts = Counter()
for r in range(3,9):
    for s in range(2,16//r+1):
        for K in combinations_with_replacement(range(r,17-(s-1)*r),s):
            if sum(K)>16: continue
            (before,after),surv = run(r,K)
            if before: all_counts[r,s] += before
            if after:
                print("r,k,e:",r,K,16-sum(K),"shape survivors:",after,
                      "examples:",surv[:8])
print("unordered shape profiles before pair filter:", sorted(all_counts.items()))
```
