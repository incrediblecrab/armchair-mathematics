```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye, hstack

start = monotonic()

def tr(p):
    return tuple(sum(x >= j for x in p) for j in range(1, p[0]+1))

@cache
def columns(r, h, right):
    return tuple(v for v in combinations(range(r), h)
                 if all(i <= j for i, j in zip(v, right)))

def expand(a, b):
    states = {(a, ()): 1}
    for h in reversed(tr(b)):
        nxt = defaultdict(int)
        for (p, right), v in states.items():
            for col in columns(len(a), h, right):
                q = list(p)
                for i in col:
                    q[i] += 1
                    if i and q[i] > q[i-1]:
                        break
                else:
                    nxt[tuple(q), col] += v
        states = nxt
    out = Counter()
    for (p, _), v in states.items():
        out[p] += v
    return out

def connected(a, c):
    rows = [i for i in range(len(a)) if c[i] > a[i]]
    return bool(rows) and all(c[i+1] > a[i] for i in range(rows[0], rows[-1]))

def candidates(r):
    parts = [tuple(sum(g[i:]) for i in range(r))
             for g in product((1, 2), repeat=r-1)]
    keys = Counter()
    for i, a in enumerate(parts):
        for b in parts[i:]:
            for c, v in expand(a, b).items():
                if v != 3 or c[0] < 8:
                    continue
                copies = int(connected(a, c)) + int(a != b and connected(b, c))
                if copies:
                    bt, at = sorted((tr(a), tr(b)), key=lambda p: (len(p), p))
                    keys[at, bt, tr(c)] += copies
    return keys

def modular_rank(A, p=65521):
    A = A % p
    k = 0
    for j in range(A.shape[1]):
        pivots = np.flatnonzero(A[k:, j])
        if not len(pivots):
            continue
        i = k + pivots[0]
        A[[k, i]] = A[[i, k]]
        f = A[k+1:, j:j+1] * pow(int(A[k, j]), -1, p) % p
        A[k+1:, j:] = (A[k+1:, j:] - f*A[k, j:]) % p
        k += 1
    return k

def dimension_bound(a, b, c):
    # z = (x_ij, M), where x_ij counts letter j in skew row i.
    # Work directly on the horizontal stretch of the transposed triple.
    n, d = len(c), len(b)
    a = np.array(a + (0,)*(n-len(a)), dtype=np.int64)
    delta = np.array(c) - a
    cells = [(i, j) for i in range(n) if delta[i] for j in range(min(i+1, d))]
    N = len(cells)+1
    unit = np.eye(N, dtype=np.int64)
    M = unit[-1]
    X = np.zeros((n, d, N), dtype=np.int64)
    for k, (i, j) in enumerate(cells):
        X[i, j, k] = 1

    # E z = 0: prescribed row lengths and content.
    E = np.vstack((X.sum(axis=1) - delta[:, None]*M,
                   X.sum(axis=0) - np.array(b)[:, None]*M))
    E = E[np.any(E, axis=1)]

    # G z >= 0: nonnegativity, strict columns, and ballot reading word.
    R = X.cumsum(axis=1)
    strict = -R[1:].copy()
    strict[:, 1:] += R[:-1, :-1]
    strict += (a[:-1]-a[1:])[:, None, None]*M
    P = X.cumsum(axis=0)
    ballot = (P-X)[:, :-1] - P[:, 1:]
    G = np.vstack((unit[:-1], strict.reshape(-1, N), ballot.reshape(-1, N)))
    G = np.unique(G[np.any(G, axis=1)], axis=0)

    # In the homogeneous cone maximize sum(t) with 0 <= t <= min(1,Gz).
    # Floating point only proposes a dual certificate. Its integer identity
    # below proves every row with positive multiplier vanishes on the cone.
    g = len(G)
    result = linprog(np.r_[np.zeros(N), -np.ones(g)],
                     A_ub=hstack((-csc_matrix(G), eye(g)), format="csc"),
                     b_ub=np.zeros(g),
                     A_eq=hstack((csc_matrix(E), csc_matrix((len(E), g))), format="csc"),
                     b_eq=np.zeros(len(E)),
                     bounds=[(None, None)]*N + [(0, 1)]*g, method="highs")
    assert result.success, result.message
    raw = np.r_[-result.ineqlin.marginals, result.eqlin.marginals]
    q = [Fraction(float(t)).limit_denominator(10**6) for t in raw]
    D = lcm(*(v.denominator for v in q))
    cert = np.array([v.numerator*(D//v.denominator) for v in q], dtype=object)
    assert all(v >= 0 for v in cert[:g])
    assert not np.any(cert @ np.vstack((G, E))), "dual identity failed"

    # At fixed M, a nonzero minor modulo p is also nonzero over Q.
    tight = G[cert[:g] > 0]
    A = np.vstack((E, tight))[:, :-1]
    return len(cells) - modular_rank(A)

for r in (4, 5):
    keys = candidates(r)
    hist = Counter()
    first = {}
    for abc, copies in keys.items():
        u = dimension_bound(*abc)
        hist[u] += copies
        first.setdefault(u, abc)
    print("input rank", r, "unreduced transposed triples up to input swap", len(keys),
          "ordered triples by certified affine-dimension upper bound", dict(hist),
          flush=True)
    for u in sorted(first):
        if u != 2:
            print("unexpected bound", u, "transposed triple", first[u], flush=True)
print("seconds", round(monotonic()-start, 2))
```
