```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

n = 14
full = (1 << n) - 1
indices = range(n)
target = Fraction(3, 8)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def canonical(w):
    return min(s[j:] + s[:j] for s in (w, w[::-1]) for j in indices)

words = Counter()
for L in combinations(indices, 5):
    w = ''.join('L' if i in L else 'R' for i in indices)
    words[canonical(w)] += 1
assert sum(words.values()) == 2002 and len(words) == 79

def ring(vertices):
    k = len(vertices)
    R = sum(1 << v for v in vertices)
    masks = []
    for h in range(1 << k):
        rot = ((h << 1) & ((1 << k) - 1)) | (h >> (k - 1))
        if h & rot:
            continue
        m = sum(1 << vertices[j] for j in bits(h))
        closed = m
        for j in bits(h):
            closed |= (1 << vertices[j-1]) | (1 << vertices[(j+1) % k])
        masks.append((m, closed))
    @cache
    def maximal(blocked):
        return tuple(m for m, closed in masks
                     if not (m & blocked) and not (R & ~(closed | blocked)))
    return R, masks, maximal

_, outer, _ = ring(tuple(indices))
assert len(outer) == 843

def integers(xs):
    fs = [Fraction(float(x)).limit_denominator(10**6) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    z = [x.numerator * (d // x.denominator) for x in fs]
    g = gcd(*z)
    assert g > 0 and min(z) >= 0
    return [v // g for v in z]

def solve(w):
    G = nx.cycle_graph(n)
    G.add_edges_from((i, n+i) for i in indices)
    rims = []
    for letter in 'LR':
        vs = tuple(i for i in indices if w[i] == letter)
        G.add_edges_from((n+vs[j-1], n+v) for j, v in enumerate(vs))
        rims.append(ring(vs))
    assert len(G) == 28 and set(dict(G.degree()).values()) == {3}
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())

    (L, _, left), (R, _, right) = rims
    masks = []
    for s, closed in outer:
        for a in left(s & L):
            for b in right(s & R):
                inner = a | b
                if not (full & ~(closed | inner)):
                    masks.append(s | (inner << n))
    A = ((np.asarray(masks, dtype=np.int64)[:, None] >> np.arange(28)) & 1)
    lp = linprog(-np.ones(28), A_ub=A, b_ub=np.ones(len(A)),
                 bounds=(0, None), method='highs-ds')
    assert lp.success, (w, lp.message)

    # Recompute the integer maximum without relying on LP rows or maximality.
    def mwis(W):
        def rim_oracle(all_sets):
            scores = [(sum(W[n+i] for i in bits(m)), m) for m, _ in all_sets]
            @cache
            def best(blocked):
                return max(pair for pair in scores if not (pair[1] & blocked))
            return best
        f, g = (rim_oracle(all_sets) for _, all_sets, _ in rims)
        ans = (-1, 0)
        for s, _ in outer:
            x, a = f(s & L)
            y, b = g(s & R)
            ans = max(ans, (sum(W[i] for i in bits(s)) + x + y,
                            s | ((a | b) << n)))
        return ans

    W = integers(lp.x)
    M, argmax = mwis(W)
    alpha, _ = mwis([1]*28)
    assert alpha == max(m.bit_count() for m in masks)
    def independent(m):
        return all(not ((m >> u) & (m >> v) & 1) for u, v in G.edges())
    assert independent(argmax) and sum(W[i] for i in bits(argmax)) == M

    dual = -lp.ineqlin.marginals
    active = np.flatnonzero(dual > 1e-10)
    counts = integers(dual[active])
    cert = [(masks[j], c) for j, c in zip(active, counts) if c]
    cover = [0]*28
    for m, c in cert:
        assert independent(m)
        for i in bits(m):
            cover[i] += c
    total = sum(c for _, c in cert)
    p = Fraction(M, sum(W))
    assert Fraction(min(cover), total) == p, (w, p, min(cover), total)
    return p, alpha, W, M, argmax, cert, min(cover), total

results = {}
for j, w in enumerate(sorted(words), 1):
    results[w] = solve(w)
    if j % 20 == 0:
        print("exactly certified", j, flush=True)

hist = Counter((r[0], r[1]) for r in results.values())
print("dihedral_orbit_sizes", dict(sorted(Counter(words.values()).items())))
print("minimax_unit_weight, chi_f, alpha, word_orbit_count, labeled_word_count")
for (p, alpha), count in sorted(hist.items()):
    labeled = sum(words[w] for w, r in results.items() if r[:2] == (p, alpha))
    print(str(p), str(1/p), alpha, count, labeled)
worst = min(r[0] for r in results.values())
extremal = [w for w, r in results.items() if r[0] == worst]
bad = [w for w, r in results.items() if r[0] < target]
print("minimum_margin_over_3/8", worst-target, "extremal_count", len(extremal),
      "strict_counterexamples", bad)
for w in dict.fromkeys([extremal[0], *bad]):
    p, alpha, W, M, argmax, cert, minimum, total = results[w]
    print("word", w, "alpha", alpha, "weights_outer_then_inner", W,
          "weight_sum", sum(W), "integer_max", M, "attaining_mask", argmax,
          "3*sumW-8*M", 3*sum(W)-8*M, "distribution_(mask,count)", cert,
          "minimum_vertex_count", minimum, "total_count", total)
```
