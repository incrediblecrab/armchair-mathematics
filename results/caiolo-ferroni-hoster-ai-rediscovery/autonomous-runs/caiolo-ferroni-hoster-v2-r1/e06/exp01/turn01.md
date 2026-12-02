```python
from itertools import product, combinations
from functools import lru_cache
from math import comb, prod, factorial
from collections import Counter
import numpy as np
import sympy as sp

planes = ((1, 2, 3), (3, 4, 5))
tails = ((3, 6, 8), (5, 6, 8))
fixed = ((1, 2), (2, 4, 6, 7), (1, 3, 5, 7, 8, 9))
grid = list(product(range(3), repeat=3))
t = sp.symbols("t")

def gamma(T, mult):
    supports = list(fixed)
    for plane, count in zip(planes + (T,), mult):
        supports.extend([plane] * count)
    n = 9 + len(supports)
    b = np.arange(512, dtype=np.int32)
    # Match the selected coordinate columns first. Match remaining columns
    # to unused rows; generic minors are nonzero exactly when matchable.
    residual = np.zeros((1 << len(supports), 512), dtype=np.int8)
    for e in range(1, len(residual)):
        bit = e & -e
        prev = residual[e ^ bit]
        best = prev.copy()
        for row in supports[bit.bit_length() - 1]:
            j = 1 << (row - 1)
            free = (b & j) == 0
            best[free] = np.maximum(best[free], 1 + prev[b[free] | j])
        residual[e] = best
    pop = np.array([i.bit_count() for i in range(512)], dtype=np.int8)
    rank = (residual + pop).ravel()
    masks = np.arange(len(rank), dtype=np.int32)
    closure = masks.copy()
    for j in range(n):
        bit = 1 << j
        closure |= (rank[masks | bit] == rank).astype(np.int32) * bit
    flats = np.flatnonzero(closure == masks).astype(np.int32)
    levels = [flats[rank[flats] == k] for k in range(10)]

    # Section 6.1: beta(D) counts maximal chains with descent set D.
    # Theorem 4.9 keeps exactly the chains with isolated ascents,
    # no ascent at position 8, weighted by t^(number of ascents).
    d = np.zeros((len(levels[1]), n, 5), dtype=np.int64)
    for j in range(n):
        u = int(closure[1 << j])
        if (u & -u) == 1 << j:
            d[np.searchsorted(levels[1], u), j, 0] = 1
    a = np.zeros_like(d)
    for k in range(1, 9):
        F, U = levels[k:k+2]
        nd = np.zeros((len(U), n, 5), dtype=np.int64)
        na = np.zeros_like(nd)
        larger = (d + a).sum(axis=1)
        smaller_no_ascent = np.zeros_like(larger)
        for j in range(n):
            bit = 1 << j
            larger -= d[:, j] + a[:, j]
            target = closure[F | bit]
            delta = target ^ F
            take = np.flatnonzero((delta & -delta) == bit)
            dest = np.searchsorted(U, target[take])
            np.add.at(nd[:, j], dest, larger[take])
            if k < 8:
                np.add.at(na[:, j, 1:], dest, smaller_no_ascent[take, :-1])
            smaller_no_ascent += d[:, j]
        d, a = nd, na
    g = tuple(map(int, (a + d).sum(axis=(0, 1))))
    # Independent constant-term check by the spanning-subset formula for mu.
    parity = np.array([(-1)**i.bit_count() for i in range(1 << len(supports))])
    mu = int((parity[:, None] * (1 - 2*(pop % 2))[None, :]
              * (rank.reshape(-1, 512) == 9)).sum())
    assert g[0] == -mu and g[4] > 0
    return g

def differences(values):
    rows = {}
    for u in grid:
        terms = [(prod((-1)**(a-b) * comb(a, b) for a, b in zip(u, v)), g)
                 for v, g in values.items() if all(b <= a for a, b in zip(u, v))]
        rows[u] = tuple(sum(w*g[j] for w, g in terms) for j in range(5))
    return rows

def evaluate(rows, v):
    terms = [(prod(comb(b, a) for a, b in zip(u, v)), g) for u, g in rows.items()]
    return tuple(sum(w*g[j] for w, g in terms) for j in range(5))

@lru_cache(None)
def root_test(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(signs):
        signs = [s for s in signs if s]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    left = variations([sp.sign(p.LC()) * (-1)**p.degree() for p in chain])
    right = variations([sp.sign(p.eval(0)) for p in chain])
    return int(Q.degree()), int(left-right)

for T in tails:
    vals = {u: gamma(T, u) for u in grid}
    D = differences(vals)
    assert D[2, 2, 0] == (11, 2770, 43625, 94803, 16977)
    for v in [(3, 1, 2), (1, 3, 1), (0, 2, 3)]:
        assert gamma(T, v) == evaluate(D, v)
    print("T =", T, "D rows in lexicographic (i,j,k) order:", flush=True)
    print(list(D.values()), flush=True)
    limits = Counter()
    failures = []
    for s in (1, 2, 3):
        for axes in combinations(range(3), s):
            rest = [i for i in range(3) if i not in axes]
            for fixedvals in product((0, 1, 2, 4, 8), repeat=len(rest)):
                v = [0]*3
                for i, z in zip(rest, fixedvals):
                    v[i] = z
                seq = []
                for N in range(2*s+1):
                    for i in axes:
                        v[i] = N
                    seq.append(evaluate(D, v))
                degree = 0
                leading = seq[0]
                while len(seq) > 1:
                    seq = [tuple(y-x for x, y in zip(g, h)) for g, h in zip(seq, seq[1:])]
                    if any(seq[0]):
                        degree += 1
                        leading = seq[0]
                    else:
                        # A missing lower Newton coefficient need not imply termination.
                        actual_order = 2*s+1-len(seq)
                        for order in range(actual_order+1, 2*s+1):
                            seq = [tuple(y-x for x, y in zip(g, h)) for g, h in zip(seq, seq[1:])]
                            if any(seq[0]):
                                degree, leading = order, seq[0]
                        break
                result = root_test(leading)
                limits[(s, degree, result)] += 1
                if result[0] != result[1]:
                    failures.append((axes, fixedvals, degree, leading, result))
    print("limit counts (number of growing axes, N-degree, (sqf degree, negative roots)):",
          dict(limits), "deficient:", failures, flush=True)
    counts, hits = Counter(), []
    for v in product((0, 1, 2, 3, 7, 31, 127, 1024), repeat=3):
        g = evaluate(D, v)
        result = root_test(g)
        counts[result] += 1
        if result[0] != result[1]:
            hits.append((v, g, result))
    print("finite counts:", dict(counts), "hits:", hits[:10], flush=True)
```
