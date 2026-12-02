```python
from functools import cache
from math import prod
import numpy as np

@cache
def splits(h, colors):
    if colors == 1:
        return ((h,),)
    return tuple((x,) + tail for x in range(h + 1)
                 for tail in splits(h - x, colors - 1))

@cache
def allocations(h, colors):
    return np.array(splits(h, colors), dtype=np.int16)

def size_patterns(budget, lo=1, pattern=()):
    yield pattern
    for s in range(lo, budget + 1):
        for h in range(1, budget // s + 1):
            yield from size_patterns(budget - s*h, s + 1, pattern + ((s, h),))

def test(n, L):
    W, m = 5*L, 2*n - 1
    labels = [(L-1)//2] + [L-1]*(n-1) + [(L-1)//2]
    k = sum(labels)
    M = 2*k + 2*n
    lam = [sum(labels[i:]) for i in range(n+1)]

    # Numerator multiplicities of (1-q^d), indexed by d modulo M.
    theta_num = [0]*M
    theta_num[0] = n
    for i in range(1, n+1):
        for j in range(i+1, n+1):
            for a in (lam[i]-lam[j]-i+j, lam[i]+lam[j]+2*n-i-j+1):
                assert 0 < a < M
                theta_num[a] += 1
                theta_num[M-a] += 1
    colors = lambda d: n - d % 2
    cap_num = [colors(r//L) if r % L == 0 else 0 for r in range(M)]
    assert M == 2*n*L and theta_num == cap_num
    print("n,L,labels,modulus:", n, L, labels, M,
          "numerator residues:", [(r,v) for r,v in enumerate(theta_num) if v],
          flush=True)

    # In 1-based odd colours slot j is size 2j; in even colours it is 2j-1.
    # A path meeting a nonzero cell cannot reach beyond size W+m-1.
    slots = (W+m+2)//2 + 1
    both, path_only, cap_only, neither = ([0]*(W+1) for _ in range(4))
    for pattern in size_patterns(W):
        w = sum(s*h for s,h in pattern)
        groups = [(s, allocations(h, colors(s))) for s,h in pattern]
        count = prod(len(opts) for _,opts in groups)
        for start in range(0, count, 2048):
            b = min(2048, count-start)
            rank = np.arange(start, start+b, dtype=np.int64)
            f = np.zeros((m, b, slots), dtype=np.int16)
            f[0,:,0], f[-1,:,0] = labels[0], labels[-1]
            for t in range(1,n):
                f[2*t-1,:,0] = labels[t]
            for s,opts in groups:
                f[s%2::2,:, (s+1)//2] = opts[rank % len(opts)].T
                rank //= len(opts)
            capped = f[:,:,1:].max(axis=(0,2)) < L
            dp = f[0]
            for row in range(1,m):
                pred = dp.copy()
                if row % 2:
                    np.maximum(dp[:,1:], dp[:,:-1], out=pred[:,1:])
                else:
                    np.maximum(dp[:,:-1], dp[:,1:], out=pred[:,:-1])
                dp = pred + f[row]
            path = dp.max(axis=1) <= k
            both[w] += int(np.count_nonzero(path & capped))
            path_only[w] += int(np.count_nonzero(path & ~capped))
            cap_only[w] += int(np.count_nonzero(~path & capped))
            neither[w] += int(np.count_nonzero(~path & ~capped))

    # Independent coefficient checks on the capped and unrestricted enumeration.
    def coefficients(maxfreq):
        a = [1] + [0]*W
        for s in range(1,W+1):
            for _ in range(colors(s)):
                a = [sum(a[t-h*s] for h in range(min(maxfreq,t//s)+1))
                     for t in range(W+1)]
        return a
    assert coefficients(L-1) == [x+y for x,y in zip(both,cap_only)]
    assert coefficients(W) == list(map(sum, zip(both,path_only,cap_only,neither)))
    print("weight 0..", W, "\npath only:", path_only, "\ncap only: ", cap_only)
    print("RHS coefficients:", coefficients(L-1))
    print("discrepancies (weight,LHS,RHS):",
          [(w,both[w]+path_only[w],both[w]+cap_only[w]) for w in range(W+1)
           if path_only[w] != cap_only[w]], flush=True)

for n,L in ((3,3),(4,3),(3,5)):
    test(n,L)
```
