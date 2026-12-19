```python
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

N, K, target = 511, 15, 109
A = np.arange(512, dtype=np.int32)
rank = int.bit_count
le = (A[:, None] & A[None, :]) == A[:, None]
lt = le & ~np.eye(512, dtype=bool)
weights = (0, 224, 189, 144, 84)
probes = [s for s in range(512) if 1 <= rank(s) <= 4]

def sub(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

def width(ids):
    g = csr_matrix(lt[np.ix_(ids, ids)])
    return len(ids) - np.count_nonzero(maximum_bipartite_matching(g, perm_type="column") >= 0)

def cellsig(s, t, cells):
    return tuple((rank(s & c), rank(t & c)) for c in cells)

# Positive t4: fix K shattered but neither K nor its complement selected.
# U=K union X witnesses the full trace; V=Y witnesses the empty trace.
# X,Y are subsets of the five outside points; Y is not contained in X.
# The four cell sizes below quotient outside permutations. Complementing B
# preserves K and interchanges the "both" and "neither" cells.
roots = []
for both in range(6):
    for xonly in range(6-both):
        for yonly in range(1,6-both-xonly):
            neither = 5-both-xonly-yonly
            if both > neither or not 1 <= both+xonly <= 4 or not 1 <= both+yonly <= 4:
                continue
            sizes = both, xonly, yonly, neither
            cells, pos = [K], 4
            for z in sizes:
                cells.append(((1 << z)-1) << pos)
                pos += z
            _, b, x, y, n = cells
            U, V = K | b | x, b | y
            ok = ~(lt[U] | lt[:, U] | lt[V] | lt[:, V])
            ok[[K, N ^ K]] = False
            ids = A[ok]
            roots.append((sizes, cells, U, V, ids, width(ids)))

print("root widths (both,X-only,Y-only,neither : width):",
      [(r[0],r[-1]) for r in roots], flush=True)

survived = 0
for sizes, cells, U, V, ids, w in roots:
    if w < target:
        continue
    rootlt = lt[np.ix_(ids,ids)]
    cache = {}
    calls = 0
    def possible(s,t,anchor):
        global calls
        key = (anchor, cellsig(s,t,cells))
        if key not in cache:
            keep = ((ids != s) & (ids != (N ^ s))) if anchor else ((ids & s) != t)
            if (anchor and (U in (s,N^s) or V in (s,N^s))) or (
                not anchor and ((U&s)==t or (V&s)==t)
            ) or keep.sum() < target or len(set((ids[keep]&K).tolist())) != 16:
                ans = False
            else:
                g = csr_matrix(rootlt[np.ix_(keep,keep)])
                ans = int(keep.sum()) - np.count_nonzero(
                    maximum_bipartite_matching(g,perm_type="column") >= 0
                ) >= target
                calls += 1
            cache[key] = ans
        return cache[key]

    avail = Counter()
    ub = 252*target
    for s in probes:
        i = rank(s)
        missing = any(possible(s,t,False) for t in sub(s))
        if missing:
            avail[i] += 1
            ub += weights[i]
        elif i == 4 and possible(s,0,True):
            avail[5] += 1
            ub += 42
    survives = avail[4] >= 11 and ub > 31752
    survived += survives
    print(sizes, "width",w,"possible missing probes by size",
          [avail[i] for i in range(1,5)],"extra unanchored",avail[5],
          "integer score UB",ub,"matching calls",calls,"open",survives,flush=True)
print("size-109 witness roots:",len(roots),"width-feasible:",
      sum(r[-1]>=target for r in roots),"still open:",survived)
```
