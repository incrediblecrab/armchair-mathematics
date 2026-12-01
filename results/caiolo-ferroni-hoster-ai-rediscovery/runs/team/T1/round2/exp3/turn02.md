```python
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict
from functools import lru_cache
from math import perm
import numpy as np

def labeled_gamma(L):
    n, r = sum(L), sum(L) - 4
    d, full = (r - 1) // 2, (1 << n) - 1
    assert perm(n, r) < 2**63  # A sequence of cover labels determines its chain.
    classes = [tuple(1 << j for j in range(sum(L[:i]), sum(L[:i+1])))
               for i in range(8)]
    forbidden = {(0,1,2,3), (0,1,4,5), (0,1,6,7), (2,3,4,5), (2,3,6,7)}

    # Enumerate labeled bases, without using the series rank or flat oracle.
    independent = np.zeros(1 << n, dtype=bool)
    for B in combinations(range(8), 4):
        if B not in forbidden:
            missing = [classes[i] for i in range(8) if i not in B]
            independent[[full ^ sum(choice) for choice in product(*missing)]] = True
    for j in range(n):
        A = independent.reshape(-1, 2, 1 << j)
        A[:, 0] |= A[:, 1]
    masks, sizes = subset_arrays(n)
    rank = np.where(independent, sizes, 0)
    for j in range(n):
        A = rank.reshape(-1, 2, 1 << j)
        np.maximum(A[:, 0], A[:, 1], out=A[:, 1])
    assert rank[-1] == r
    closure = masks.copy()
    for j in range(n):
        closure |= (rank[masks | (1 << j)] == rank).astype(np.int32) << j
    flats = [masks[(closure == masks) & (rank == k)] for k in range(r + 1)]
    idx = np.empty(1 << n, dtype=np.int32)
    for row in flats:
        idx[row] = np.arange(len(row))
    assert list(flats[0]) == [0] and list(flats[-1]) == [full]

    # Theorem 4.9: count saturated chains by number of ascents, allowing
    # neither consecutive ascents nor a final ascent. The cover label is
    # the least added point. D and A remember how the last comparison ended.
    D = np.zeros((n, 1, d + 1), dtype=np.int64)
    A = np.zeros_like(D)
    for k in range(r):
        X = flats[k]
        newD = np.zeros((n, len(flats[k+1]), d+1), dtype=np.int64)
        newA = np.zeros_like(newD)
        total = D + A
        higher = total.sum(axis=0)
        lowerD = np.zeros_like(higher)
        if k == 0:
            higher[0, 0] = 1  # Virtual first comparison, not an ascent.
        for j in range(n):
            higher -= total[j]
            bit = 1 << j
            Y = closure[X | bit]
            delta = Y ^ X
            take = (delta & -delta) == bit
            dst = idx[Y[take]]
            np.add.at(newD[j], dst, higher[take])
            if 0 < k < r-1:
                np.add.at(newA[j, :, 1:], dst, lowerD[take, :-1])
            lowerD += D[j]
        D, A = newD, newA
    return tuple(map(int, D.sum(axis=(0, 1))))

@lru_cache(None)
def subset_arrays(n):
    return (np.arange(1 << n, dtype=np.int32),
            np.fromiter((i.bit_count() for i in range(1 << n)), np.int8))

def eval_scaled(g, k):
    a, b = -(1 << max(k, 0)), 1 << max(-k, 0)
    return sum(c * a**i * b**(len(g)-1-i) for i, c in enumerate(g))

benchmarks = {
    (1,1,1,1,2,3,3,3): (359,485063,24770997,194590371,277198011,37009023),
    (2,3,3,3,1,1,1,1): (412,567055,29026668,228186254,325067282,43382466),
}
separators = {3: (-6,-2), 4: (-7,-3), 5: (-8,-3,-1),
              6: (-9,-4,-2), 7: (-10,-5,-2,0)}
types = list(combinations_with_replacement((1,2,3), 2))
halves = list(combinations_with_replacement(types, 2))
by_degree = defaultdict(list)
for e, exponents in separators.items():
    gs = []
    for (a,b), (c,d) in product(halves, repeat=2):
        L = a+b+c+d
        if sum(L) != 8+e:
            continue
        g = labeled_gamma(L)
        if L in benchmarks:
            assert g == benchmarks[L]
            print("labeled benchmark", L, g, flush=True)
        assert all(v > 0 for v in g) and len(exponents) == len(g)-2
        for i,k in enumerate(exponents, 1):
            assert (-1)**i * eval_scaled(g, k) > 0, (L, g, k)
        gs.append(g)
        by_degree[len(g)-1].append(g)
    print("labeled flag sweep: excess, orbits, distinct G, g0 range",
          e, len(gs), len(set(gs)), (min(g[0] for g in gs), max(g[0] for g in gs)),
          flush=True)

for d, gs in sorted(by_degree.items()):
    exps = []
    for k in range(-20, 10):
        if len(exps) < d-1 and all((-1)**(1+len(exps))*eval_scaled(g,k) > 0 for g in gs):
            exps.append(k)
    print("common interior separators across all orbits of degree", d,
          "exponents", exps, "of", d-1, "needed")
```
