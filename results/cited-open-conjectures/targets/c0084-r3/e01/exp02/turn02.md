```python
from itertools import combinations
from collections import Counter
import numpy as np

def inspect(n):
    I = np.arange(n)
    bar = 2*n-1
    subs = [s for k in range(4) for s in combinations(range(n), k)]
    masks = np.array([sum(1 << i for i in s) for s in subs])
    idx = np.full(1 << n, -1, dtype=int)
    idx[masks] = np.arange(len(subs))
    mask = np.repeat(masks, n)
    p = np.tile(I, len(subs))
    F = len(p)
    parts = np.repeat(np.array([s+(n,)*(3-len(s)) for s in subs]), n, axis=0)
    letters = np.where((mask[:, None] >> I) & 1, bar-I, I)
    mark = letters[np.arange(F), p]
    win = np.column_stack((mark, np.sort(np.where(I == p[:, None], -1, letters), axis=1)[:, :0:-1]))
    L = (n-1)*(n-2)//2 + ((letters >= n)*(n-I)).sum(1) + (letters < mark[:, None]).sum(1)
    negbit = np.r_[np.zeros(n, dtype=int), 1 << I[::-1]]
    labels = [(i,i,-1) for i in I] + [(i,j,s) for i,j in combinations(I,2) for s in (1,-1)]
    A = np.empty((F, len(labels)), dtype=np.int32)
    keep = np.empty_like(A, dtype=bool)
    for k,(i,j,s) in enumerate(labels):
        r = np.arange(2*n)
        r[i], r[j] = (j,i) if s == 1 else (bar-j,bar-i)
        r[bar-i],r[bar-j] = bar-r[i],bar-r[j]
        y = r[win]
        b = idx[negbit[y].sum(1)]
        A[:,k] = np.where(b < 0, F, n*b + np.minimum(y[:,0],bar-y[:,0]))
        keep[:,k] = (y[:,1:-1] > y[:,2:]).all(1)
    up = np.r_[L, -1][A] > L[:,None]
    simple = np.array([((i+1 == j and s == 1) or i == j == n-1) for i,j,s in labels])
    def word(top, j, x):
        return tuple(v for i in I if (v := (int(i in top) + 2*int(i == j)
                     + 4*int(bool(mask[x] & (1 << i))) + 8*int(i == p[x]))))
    patterns = [Counter(), Counter()]
    visstats = [Counter(), Counter()]
    examples = [{}, {}]
    pertop = [{}, {}]
    for top in combinations(range(n), 3):
        partok = (parts >= top).all(1)
        for h,j in enumerate(top[1:]):
            w = n*idx[sum(1 << i for i in top)] + j
            inside = partok & (mark <= mark[w])
            d = np.r_[inside, False][A].sum(1)
            q = d - L[w]
            hits = up & np.r_[inside & (q > 0), False][A]
            xx = np.flatnonzero(inside & (q == 0) & hits.any(1))
            pertop[h][tuple(i+1 for i in top)] = len(xx)
            for x in xx:
                v = np.flatnonzero(hits[x] & keep[x])
                pos = np.flatnonzero(hits[x])
                key = (len(v), bool((simple[v]).any()), bool((mark[A[x,v]] != mark[x]).any()),
                       int(q[A[x,v]].max()) if len(v) else -1, len(pos)-len(v))
                visstats[h][key] += 1
                pat = word(top,j,x)
                patterns[h][pat] += 1
                if pat not in examples[h]:
                    examples[h][pat] = (tuple(i+1 for i in top), tuple(i+1 for i in subs[x//n]),
                                        int(p[x]+1), [(int(labels[k][0]+1),int(labels[k][1]+1),int(labels[k][2])) for k in v])
    for h in (0,1):
        print(("middle","last")[h], "lookup bottoms by number of visible, any simple, any mark-change, max visible Q, number hidden:",
              sorted(visstats[h].items()))
        print("per-top histogram", sorted(Counter(pertop[h].values()).items()))
        print("examples for each relative order type (bits 1=top negative, 2=top mark, 4=bottom negative, 8=bottom mark):")
        for pat,cnt in sorted(patterns[h].items()):
            print(pat, cnt, examples[h][pat])
inspect(9)
```
