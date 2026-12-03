```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from collections import Counter

@lru_cache(None)
def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * v * det(tuple(r[:j] + r[j+1:] for r in rows[1:]))
               for j, v in enumerate(rows[0]) if v)

@lru_cache(None)
def packing(n, blocks):
    # At a vertex with k positive weights, k tight coordinate constraints
    # are independent after restricting to the positive support.
    best = F(0)
    for k in range(1, min(n, len(blocks)) + 1):
        for S in combinations(blocks, k):
            A = tuple(tuple((s >> i) & 1 for s in S) for i in range(n))
            for tight in combinations(A, k):
                D = det(tight)
                if not D:
                    continue
                z = [F(det(tuple(r[:j] + (1,) + r[j+1:] for r in tight)), D)
                     for j in range(k)]
                if min(z) >= 0 and all(sum(v*w for v,w in zip(r,z)) <= 1 for r in A):
                    best = max(best, sum(z))
    return best

def budget(T, rows0, rows1, strict):
    # R=sqrt(T). Need a<R, d<R, and (R-a)(R-d)>bc for every row pair.
    # With weak inequalities this tests the *infimum* budget squared <= T.
    cmp = (lambda x,y: x > y) if strict else (lambda x,y: x >= y)
    for a,b in rows0:
        for c,d in rows1:
            X = T + a*d - b*c
            if not (cmp(T,a*a) and cmp(T,d*d) and cmp(X,0)
                    and cmp(X*X,(a+d)**2*T)):
                return False
    return True

for n in range(5):
    N = 1 << n
    maps = [tuple(sum(((x >> i) & 1) << p[i] for i in range(n))
                  for x in range(N)) for p in permutations(range(n))]
    seen = set()
    counts = Counter()
    equality = None
    for t in range(0, 1 << N, 2):  # f(0)=0
        if t in seen:
            continue
        ones = [x for x in range(1,N) if t >> x & 1]
        seen.update(sum(1 << p[x] for x in ones) for p in maps)
        counts["orbits"] += 1
        if not ones:
            continue
        minimal = tuple(x for x in ones if not any((y & x) == y for y in ones if y < x))
        W = packing(n, minimal)
        rows = [set(), set()]
        for x in range(N):
            v = (t >> x) & 1
            dirs = [i for i in range(n) if ((t >> (x ^ (1 << i))) & 1) != v]
            b = sum((x >> i) & 1 for i in dirs)
            rows[v].add((len(dirs)-b,b))
        counts["strict_hits"] += budget(W, *rows, strict=True)
        if W > 1:
            counts["W>1"] += 1
            T = 4*W/3
            counts["ratio>3/4_with_W>1"] += budget(T, *rows, strict=True)
            if equality is None and budget(T, *rows, strict=False) and not budget(T, *rows, strict=True):
                equality = (hex(t), str(W), sorted(rows[0]), sorted(rows[1]))
    assert len(seen) == 1 << (N-1)
    print(n, dict(counts), "first ratio=3/4 with W>1:", equality)
```
