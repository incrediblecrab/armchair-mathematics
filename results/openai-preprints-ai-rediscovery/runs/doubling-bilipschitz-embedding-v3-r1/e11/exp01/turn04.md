```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import isqrt
import numpy as np

# Endpoints at level l are 2^(-l) e_i / sqrt(2), so each demand
# at that level has rational length 2^(-l).
n = 5
edges = list(combinations(range(n), 2))
blocks = [{0,1,2}, {2,3,4}, {0,3,4}, {1,3,4}]
schedules = {
    "one shell": [0]*len(edges),
    "by later index": [j-1 for i,j in edges],
    "three marks per shell": [next(t for t,B in enumerate(blocks) if i in B and j in B)
                              for i,j in edges],
    "one demand per shell": list(range(len(edges))),
}

cuts = [sum(1 << e for e,(i,j) in enumerate(edges)
            if (U >> i) & 1 and not (U >> j) & 1) for U in range(1 << n)]

@lru_cache(None)
def cut_number(mask):
    if not mask:
        return 0
    bit = mask & -mask
    return 1 + min(cut_number(mask & ~c) for c in cuts if c & bit)

def experiment(levels, J):
    scale = 1 << 30
    pts = sorted({(l,i) for l,ij in zip(levels, edges) for i in ij})
    demands = [(pts.index((l,i)), pts.index((l,j)), (scale >> l)//(J*J))
               for l,(i,j) in zip(levels, edges)]
    assert all((scale >> l) % (J*J) == 0 for l in levels)
    lo = np.zeros((len(pts),len(pts)), dtype=np.int64)
    hi = lo.copy()
    for a,(l,i) in enumerate(pts):
        for b,(m,j) in enumerate(pts):
            u,v = scale >> l, scale >> m
            w = ((u-v)**2 if i == j else u*u+v*v)//2
            s = isqrt(w)
            lo[a,b], hi[a,b] = s, s + (s*s != w)

    def signed_families(D):
        # D[u,v] bounds g(v)-g(u). Maintain its shortest-path closure.
        for h in range(len(pts)):
            D = np.minimum(D, D[:,h,None] + D[h,None,:])
        feasible = set()
        masks = set()
        def visit(e, M, word, mask):
            if e == len(edges):
                feasible.add(word)
                masks.add(mask)
                return
            visit(e+1, M, 3*word, mask)
            a,b,t = demands[e]
            for digit,(u,v) in enumerate(((a,b),(b,a)),1):
                # Add g(v)-g(u) <= -t iff it creates no negative cycle.
                if M[v,u] >= t:
                    N = np.minimum(M, M[:,u,None] - t + M[v,None,:])
                    visit(e+1, N, 3*word+digit, mask | (1 << e))
        visit(0, D, 0, 0)
        return feasible, masks

    floor_words, masks = signed_families(lo)
    ceil_words, _ = signed_families(hi)
    assert floor_words == ceil_words, "Rounding did not certify every orientation"
    hist = sorted(Counter(cut_number(mask) for mask in masks).items())
    return len(floor_words), hist, (1 << len(edges))-1 in masks

for name, levels in schedules.items():
    for J in [1,2]:
        words,hist,full = experiment(levels,J)
        print(name, "J =", J, "feasible signed families =", words,
              "mask counts by minimum cuts =", hist, "all demands feasible =", full)
```
