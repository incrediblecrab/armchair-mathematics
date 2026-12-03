```python
import itertools, math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np

# Exhaust all gates through 5 inputs, including every invertible binary
# re-encoding. Normalize only the first Shannon slice under cube symmetries.
def slice_tables(k):
    m = 1 << k
    words = np.arange(1 << m, dtype=np.int64)
    bits = (words[:, None] >> np.arange(m)) & 1
    H = np.array([[(-1)**((u & v).bit_count()) for v in range(m)]
                  for u in range(m)], dtype=np.int16)
    W = (1 - 2*bits).astype(np.int16) @ H
    gens = [words ^ ((1 << m)-1)]
    pts = np.arange(m)
    for i in range(k):
        gens.append(bits[:, pts ^ (1 << i)] @ (1 << pts))
    for i in range(k-1):
        diff = ((pts >> i) ^ (pts >> (i+1))) & 1
        gens.append(bits[:, pts ^ ((3 << i)*diff)] @ (1 << pts))
    visited = bytearray(len(words))
    reps = []
    for w in range(len(words)):
        if visited[w]:
            continue
        reps.append(w)
        stack = [w]
        visited[w] = 1
        while stack:
            v = stack.pop()
            for g in gens:
                j = int(g[v])
                if not visited[j]:
                    visited[j] = 1
                    stack.append(j)
    return W, reps

def search(n):
    m = 1 << (n-1)
    den = 2*m
    W, reps = slice_tables(n-1)
    powers = 1 << np.arange(den, dtype=np.int64)
    singles = [1 << i for i in range(n-1)]
    imasks = [sum(1 << j for j in range(den) if j & (1 << i)) for i in range(n)]
    common = math.lcm(*range(1, math.comb(n,n//2)+1))
    @lru_cache(None)
    def mix(ms):
        rows = [s for s in range(den) if ms & (1 << s)]
        q = [sum(bool(s & (1 << i)) for s in rows) for i in range(n)]
        assert all(q) and all(common % v == 0 for v in q)
        return [len(rows)*(common//v) for v in q]
    counts = Counter()
    unresolved = set()
    @lru_cache(None)
    def refine(ms, a):
        rows = np.array([[(s >> i) & 1 for i in range(n)] for s in range(den)
                         if ms & (1 << s)])
        q = rows.sum(axis=0)
        N = len(rows)
        for k in range(1,251):
            q += rows[np.argmax(rows @ ((np.asarray(a)/q)**2))]
            N += 1
            if sum(Fraction(x*x*N, int(v)*den*den) for x,v in zip(a,q)) <= 1:
                return k
        return 0
    for w in reps:
        h = W[w]
        # If the full mask is supported, its point mass works by Parseval.
        # If a singleton is zero, set its weight to zero and pin the input:
        # one slice retains at least the signed weighted linear objective,
        # and projecting supports onto the slice cannot increase their cost.
        V = W[W[:,-1] == h[-1]]
        A = np.abs(np.column_stack([V[:,i]+h[i] for i in singles] + [h[0]-V[:,0]]))
        keep = (A != 0).all(axis=1)
        V, A = V[keep], A[keep].astype(np.int64)
        if not len(A):
            continue
        counts["cases"] += len(A)
        spec = np.column_stack([h+V,h-V])
        orig = (spec != 0) @ powers
        down = orig.copy()
        strict = np.zeros_like(down)
        for i, mask in enumerate(imasks):
            lower = (down & mask) >> (1 << i)
            strict |= lower
            down |= lower
        maxs = orig & ~strict
        uni, inv = np.unique(maxs, return_inverse=True)
        mult = np.array([mix(int(s)) for s in uni])[inv]
        hard = ((A*A*mult).sum(axis=1) > common*den*den)
        counts["uniform certificate"] += int((~hard).sum())
        for s, av in zip(maxs[hard], A[hard]):
            key = int(s), tuple(map(int,av))
            k = refine(*key)
            if k:
                counts["augmented certificate"] += 1
                counts["max augmentations"] = max(k, counts["max augmentations"])
            else:
                unresolved.add(key)
    print("n", n, "slice orbits", len(reps), dict(counts),
          "unresolved distinct profiles", len(unresolved),
          list(sorted(unresolved))[:3], flush=True)

for n in range(1,6):
    search(n)
```
