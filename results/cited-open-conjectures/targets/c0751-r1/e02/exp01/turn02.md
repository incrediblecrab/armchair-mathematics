```python
from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt

def certificate(r):
    h = isqrt(r)
    pts = [p for p in product(range(-h, h+1), repeat=3) if sum(a*a for a in p) == r]
    def rep(p):
        return min(p, p[1:]+p[:1], p[2:]+p[:2])
    reps = sorted({rep(p) for p in pts})
    n = len(reps)
    orbitbit = {p: 1 << reps.index(rep(p)) for p in pts}

    # A monomial is the bit mask of its variables; multiplication is union.
    rows = defaultdict(set)
    for p, q in combinations(pts, 2):
        v = tuple(a-b for a, b in zip(p, q))
        g = gcd(*v) * (1 if next(a for a in v if a) > 0 else -1)
        d = tuple(a//g for a in v)
        rows[d].symmetric_difference_update([orbitbit[p] | orbitbit[q]])
    equations = {tuple(sorted(row)) for row in rows.values() if row}
    equations.add(tuple(1 << i for i in range(n)))  # even size
    singles = [1 << i for i in range(n)]
    pairs = [a | b for a, b in combinations(singles, 2)]
    triples = [a | b | c for a, b, c in combinations(singles, 3)]
    idx = {v: i for i, v in enumerate(singles + pairs + triples)}

    def insert(basis, x):
        while x:
            k = x.bit_length()-1
            if k not in basis:
                basis[k] = x
                return
            x ^= basis[k]

    for degree in (2, 3):
        basis = {}
        nr = 0
        for row in sorted(equations, key=lambda a: (len(a), a)):
            spare = degree - max(v.bit_count() for v in row)
            factors = [0] + (singles if spare >= 1 else []) + (pairs if spare >= 2 else [])
            for f in factors:
                x = 0
                for m in row:
                    x ^= 1 << idx[m | f]
                insert(basis, x)
                nr += 1
        # The degree >= 2 columns are the high bits, so these pivot counts
        # also give the rank after deleting the linear columns.
        high_rank = sum(k >= n for k in basis)
        print("r", r, "degree", degree, "generated rows", nr, "rank", len(basis),
              "rank without linear columns", high_rank, "linear consequences",
              len(basis)-high_rank, "of", n, flush=True)
        if len(basis)-high_rank == n:
            break

for r in (41, 50, 65):
    certificate(r)
```
