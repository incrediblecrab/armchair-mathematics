```python
from itertools import combinations
from collections import Counter
import numpy as np

def check(n):
    I = np.arange(n)
    bar = 2*n - 1
    subs = [s for k in range(4) for s in combinations(range(n), k)]
    masks = np.array([sum(1 << i for i in s) for s in subs])
    idx = np.full(1 << n, -1, dtype=int)
    idx[masks] = np.arange(len(subs))
    mask = np.repeat(masks, n)
    p = np.tile(I, len(subs))
    F = len(p)
    rows = np.arange(F)
    parts = np.repeat(np.array([s+(n,)*(3-len(s)) for s in subs]), n, axis=0)
    letters = np.where((mask[:, None] >> I) & 1, bar-I, I)
    mark = letters[rows, p]
    L = ((n-1)*(n-2)//2 + ((letters >= n)*(n-I)).sum(1)
         + (letters < mark[:, None]).sum(1))

    # The next larger letter in this flag gives an actual tail-preserving
    # reflection: swap it with the mark, keeping the negative set unchanged.
    larger = letters > mark[:, None]
    nextpos = np.where(larger, letters, 2*n).argmin(axis=1)
    successor = np.where(larger.any(axis=1), n*(rows//n)+nextpos, F)

    labels = [(i,i,-1) for i in I] + [(i,j,s) for i,j in combinations(I,2) for s in (1,-1)]
    A = np.empty((F, len(labels)), dtype=np.int32)
    touches = [[] for _ in I]
    for k,(i,j,s) in enumerate(labels):
        touches[i].append(k)
        if i != j:
            touches[j].append(k)
        r = np.arange(2*n)
        r[i], r[j] = (j,i) if s == 1 else (bar-j,bar-i)
        r[bar-i],r[bar-j] = bar-r[i],bar-r[j]
        bmask = mask.copy()
        if i == j:
            bmask ^= 1 << i
        else:
            change = (((mask >> i) ^ (mask >> j)) & 1) ^ int(s == -1)
            bmask ^= change*((1 << i) | (1 << j))
        b = idx[bmask]
        mp = r[mark]
        A[:,k] = np.where(b < 0, F, n*b + np.minimum(mp,bar-mp))
    up = np.r_[L, -1][A] > L[:,None]
    missing = (1 << n)-1
    deltas = Counter()
    rescues = [Counter(), Counter()]
    failure = None
    for top in combinations(range(n), 3):
        partok = (parts >= top).all(1)
        tm = sum(1 << i for i in top)
        for h,j in enumerate(top[1:]):
            w = n*idx[tm]+j
            inside = partok & (mark <= mark[w])
            good = np.r_[inside, False][A]
            deg = good.sum(1)
            q = deg - L[w]
            assert q[w] == 0 and (q[inside] >= 0).all()
            hits = up & np.r_[inside & (q > 0), False][A]
            xx = np.flatnonzero(inside & (q == 0) & hits.any(1))
            sx = successor[xx]
            vals = np.where(np.r_[inside,False][sx], np.r_[q,-1][sx], -1)
            rescues[h].update(map(int, vals))
            if (vals <= 0).any() and failure is None:
                x = xx[np.flatnonzero(vals <= 0)[0]]
                failure = ("successor", n, top, j, subs[x//n], int(p[x]))

            if n <= 8:
                # k is the ONLY index unused by U, the sign set of X,
                # and the mark of X. These tests cover every core pattern
                # with one new coordinate: 3+3+1+1 = 8.
                union = tm | mask | (1 << p)
                for k in I:
                    xx = np.flatnonzero(inside & (union == (missing ^ (1 << k))))
                    if not len(xx):
                        continue
                    v = good[np.ix_(xx, touches[k])].sum(1) - good[w,touches[k]].sum()
                    deltas.update(map(int, v))
                    if (v < 0).any() and failure is None:
                        x = xx[np.flatnonzero(v < 0)[0]]
                        failure = ("insertion", n, top, j, subs[x//n], int(p[x]), int(k))
    print("n", n, "successor defect histogram for -b,-c", [dict(c) for c in rescues],
          "core insertion defect deltas", dict(sorted(deltas.items())), "failure", failure, flush=True)

for n in range(3,13):
    check(n)
```
