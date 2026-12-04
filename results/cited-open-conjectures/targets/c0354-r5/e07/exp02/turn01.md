```python
from math import comb
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

pc = np.array([s.bit_count() for s in range(1 << 14)], dtype=np.uint8)
cube = np.arange(1 << 13, dtype=np.uint16)
bit = 1 << 13

def katona2(n):
    m = n - n % 2
    return (1 << (n - m)) * sum(comb(m, i) for i in range(m // 2))

products = [katona2(k) * katona2(14-k) for k in range(2, 8)]
M = max(products)
print("product sizes for smaller block 2..7:", products)

def solve(x, y, d):
    X = (1 << x) - 1
    D = (1 << d) - 1
    Q = ((1 << (y-d)) - 1) << x
    Y = D | Q
    H = cube[(pc[cube & X] > x // 2) & (pc[cube & Y] <= (y-2) // 2)]
    n = len(H)
    if not n:
        return (0, 0, 0), {}
    inter = pc[H[:, None] & H]
    assert inter.min() >= 1 and pc[H[:, None] | H].max() <= 11
    edges = inter == 1
    match = maximum_bipartite_matching(csr_matrix(edges), perm_type="column")
    rows = np.flatnonzero(match >= 0)
    nu = len(rows)
    assert len(np.unique(match[rows])) == nu and edges[rows, match[rows]].all()

    # Alternating reachability; a reached matched row already has its mate reached.
    L = match < 0
    while True:
        R = edges[L].any(axis=0)
        newL = L.copy()
        newL[rows] |= R[match[rows]]
        if np.array_equal(newL, L):
            break
        L = newL
    assert (~L).sum() + R.sum() == nu and not edges[L][:, ~R].any()
    # Independent sides are L and ~R. Normalize singleton fibers to bit 1.
    twice, present = L & ~R, L | ~R
    F = np.concatenate((H[twice], H[present] | bit))
    assert len(np.unique(F)) == len(F) == 2*n - nu
    for start in range(0, len(F), 128):
        chunk = F[start:start+128, None]
        assert pc[chunk & F].min() >= 2 and pc[chunk | F].max() <= 12

    desc = {}
    if (x, y, d) == (5, 10, 2) or len(F) > M:
        blocks = (D, X ^ D, Q, (bit-1) ^ (X | Y))
        groups = {}
        for s, a, b in zip(H.tolist(), twice, present):
            typ = tuple((s & mask).bit_count() for mask in blocks)
            groups.setdefault(typ, Counter())[int(a)+int(b)] += 1
        assert all(len(c) == 1 for c in groups.values())
        # List only exceptions to the rule "double all above strict-majority
        # boundary; keep the boundary once with bit 1".
        desc = {t: next(iter(c)) for t, c in groups.items()
                if next(iter(c)) != 1 + int(t[0]+t[1] > (x+1)//2)}
    return (n, nu, len(F)), desc

results = {}
for x in (3, 5, 7):
    for y in (6, 8, 10):
        line = []
        for d in range(max(1, x+y-13), min(x, y)+1):
            triple, desc = solve(x, y, d)
            results[x, y, d] = triple
            line.append((d, *triple))
            if (x, y, d) == (5, 10, 2) or triple[2] > M:
                print("fiber-rule exceptions for", (x,y,d), ":", desc)
        print((x,y), "(overlap, traces, matching, optimal lift):", line)
best = max(v[2] for v in results.values())
print("parents:", len(results), "best:", best, "gap to product:", M-best,
      "maximizers:", [k for k,v in results.items() if v[2] == best])
```
