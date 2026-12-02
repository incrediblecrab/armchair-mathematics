```python
from collections import Counter
from functools import cache
from itertools import product

# A rooted tree is the tuple of its child trees; () is a leaf.
@cache
def path(s):
    return () if s == 1 else (path(s-1),)

def leg(t):
    d, b, c = t
    v = (path(b), path(c))
    for _ in range(d-1):
        v = (v,)
    return v

def triples(M):
    return [(d, b, M-d-b) for d in range(3, M, 2)
            for b in range(3, M-d-1, 2)]

@cache
def size(v):
    return 1 + sum(map(size, v))

def smaller_sides(v, n):
    return {s for u in v for s in ({min(size(u), n-size(u))} | smaller_sides(u, n))}

# Compute sum_over_cuts product_over_blocks W[block_size], modulo z^2.
# The unclosed root block has size i and does not yet contribute a factor.
def mul(x, y):
    return (x[0]*y[0], x[0]*y[1] + x[1]*y[0])

def add(D, i, v):
    x, y = D.get(i, (0, 0))
    D[i] = (x+v[0], y+v[1])

@cache
def fold(v, W):
    D = {1: (1, 0)}
    for u in v:
        E, closed = fold(u, W)
        F = {}
        for i, a in D.items():
            add(F, i, mul(a, closed))
            for j, b in E.items():
                add(F, i+j, mul(a, b))
        D = F
    terms = [mul(a, W[i]) for i, a in D.items()]
    return D, (sum(x for x, y in terms), sum(y for x, y in terms))

for m in (3, 2):
    n, k = 12*m+1, 6*m-1
    # Theorem 4.1: exactly one odd block s>=3; each even block weighs -2.
    W = tuple((0, 0) if s < 2 else ((0, s) if s % 2 else (-2, 0))
              for s in range(n+1))
    targets = [(6, 7), (4, 5), (10, 17)] if m == 3 else [(4, 5)]
    # For type (b,a^r), extract z after giving size b weight z and size a weight 1.
    Ws = [tuple((int(s == a), int(s == b)) for s in range(n+1)) for a, b in targets]
    assert all((n-b) % a == 0 for a, b in targets)
    groups, residuals, cover = Counter(), Counter(), Counter()
    for t, u in product(triples(6*m), triples(6*m-2)):
        v = ((), (), leg(t), leg(u))
        assert size(v) == n
        passes = len(smaller_sides(v, n)) == n//2
        coeff = (-1)**k * fold(v, W)[1][1]
        groups[passes, coeff >= 0] += 1
        residuals[coeff - (4*(t[2]+u[2]) - 2*n + 9)] += 1
        if passes:
            counts = tuple(fold(v, w)[1][1] for w in Ws)
            cover[counts.index(0) if 0 in counts else "not excluded"] += 1
            if coeff >= 0:
                print("positive two-block survivor", (t, u), "coefficient", coeff,
                      "target counts", list(zip(targets, counts)))
    print("m", m, "(two-block pass, nonnegative coefficient) histogram", sorted(groups.items()))
    print("residuals vs 4*(c1+c2)-2*n+9", sorted(residuals.items()))
    print("first zero target index histogram", cover)
```

