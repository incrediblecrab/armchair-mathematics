```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from fractions import Fraction
from sympy import Poly, ZZ, symbols

z = symbols("z")

@cache
def parts(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + p for i in range(least, n + 1)
                 for p in parts(n - i, i))

@cache
def refinements(q):
    # Number of refinements of each type inside ONE fixed labeled partition.
    if not q:
        return {(): 1}
    out = Counter()
    for a in parts(q[0]):
        den = prod(factorial(i) for i in a) * prod(factorial(t) for t in Counter(a).values())
        ways = factorial(q[0]) // den
        for b, n in refinements(q[1:]).items():
            out[tuple(sorted(a + b))] += ways * n
    return dict(out)

def convolve(a, b, J):
    c = [0] * (J + 1)
    for i, t in enumerate(a):
        if t:
            for j in range(J + 1 - i):
                c[i + j] += t * b[j]
    return c

def graph_counts(v, m, J):
    allg = [[comb(m * comb(s, 2), j) for j in range(J + 1)] for s in range(v + 1)]
    conn = {}
    for s in range(1, v + 1):
        a = allg[s].copy()
        for t in range(1, s):
            b = convolve(conn[t], allg[s - t], J)
            n = comb(s - 1, t - 1)
            a = [u - n * w for u, w in zip(a, b)]
        conn[s] = a

    @cache
    def fixed_components(p):
        if not p:
            return [1] + [0] * J
        return convolve(conn[p[0]], fixed_components(p[1:]), J)

    return {p: fixed_components(p) for p in parts(v)}

def incidence_step(r, row, ranks, F, chow=False):
    # F = L^{-1}; H = F Z. For H, the highest term of each gap weight cancels.
    a = [0] * (r + 2 - int(chow))
    for u, n in row.items():
        d = r - ranks[u]
        assert d > 0
        scale = n if d % 2 else -n
        width = d + 1 - int(chow)
        for i, c in enumerate(F[u]):
            a[i] += scale * c
            a[i + width] -= scale * c
    assert sum(a) == 0
    return tuple(accumulate(a[:-1]))

B = [(1,)]
for j in range(1, 22):
    B.append(incidence_step(j, {i: comb(j, i) for i in range(j)}, range(j), B))

def defining_kernel(ranks, rows):
    # Independent inversion of the reduced, sign-twisted reverse characteristic
    # kernel. mu[t][u] sums mu(U,T) over type-u flats in a fixed type-t flat.
    mu, H = [], []
    for t, (r, row) in enumerate(zip(ranks, rows)):
        mt = Counter({t: 1})
        moments = {}
        for w, n in row.items():
            for u, c in mu[w].items():
                mt[u] -= n * c
                if u not in moments:
                    moments[u] = [0] * (r - ranks[u])
                moments[u][ranks[w] - ranks[u]] += n * c
        mu.append({u: c for u, c in mt.items() if c})
        if t == 0:
            H.append((1,))
            continue
        a = [0] * r
        for u, moments_u in moments.items():
            sign = 1 if len(moments_u) % 2 else -1
            for j, s in enumerate(accumulate(moments_u)):
                for i, c in enumerate(H[u]):
                    a[i + j] += sign * s * c
        H.append(tuple(a))
    return H[-1]

def gamma(h):
    a = list(h)
    d = len(a) - 1
    assert a == a[::-1] and a[0] > 0
    g = []
    for i in range(d // 2 + 1):
        t = a[i]
        g.append(t)
        for j in range(d - 2*i + 1):
            a[i + j] -= t * comb(d - 2*i, j)
    assert not any(a) and min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def variations(values):
    signs = [1 if a > 0 else -1 for a in values if a != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    a = Poly.from_list(g[::-1], gens=z, domain=ZZ).sqf_part()
    degree = a.degree()
    seq = [a]
    b = a.diff()
    while not b.is_zero:
        seq.append(b)
        # Positive leading divisor makes the pseudo-remainder a POSITIVE
        # multiple of the ordinary remainder, even when b has negative lead.
        rem = a.prem(b if b.LC() > 0 else -b)
        a, b = b, (-rem).primitive()[1]
    return (degree, variations(p.LC() * (-1)**p.degree() for p in seq),
            variations(p.TC() for p in seq), variations(p.LC() for p in seq))

hist, threshold_stats = Counter(), Counter()
min_newton = None
failures = 0
for v in range(6, 12):
    types = sorted(parts(v), key=lambda p: (-len(p), p))
    h = {p: v - len(p) for p in types}
    ref = {q: refinements(q) for q in types}
    for m in (1, 2, 4, 8):
        edges = {p: m * sum(comb(s, 2) for s in p) for p in types}
        cap = {p: edges[p] - h[p] for p in types}
        K = min(12, cap[(v,)] - 1)
        J = v - 2 + K
        ways = graph_counts(v, m, J)
        for q in types:
            assert all(sum(n * ways[p][j] for p, n in ref[q].items())
                       == comb(edges[q], j) for j in range(J + 1))

        for k in range(1, K + 1):
            R = v - 1 + k
            ranks = list(range(R))
            rows = [{i: comb(j, i) for i in range(j)} for j in ranks]
            F = B[:R]
            idx = {}
            for q in types:
                if cap[q] < k:
                    continue
                r = h[q] + k
                row = Counter()
                for p, n in ref[q].items():
                    for j in range(h[p], h[p] + k):
                        c = ways[p][j]
                        if c:
                            row[j] += n * c
                    if p != q and cap[p] >= k:
                        row[idx[p]] += n
                if q == (v,):
                    H = incidence_step(r, row, ranks, F, chow=True)
                else:
                    F.append(incidence_step(r, row, ranks, F))
                idx[q] = len(ranks)
                ranks.append(r)
                rows.append(dict(row))

            g = gamma(H)
            e = len(g) - 1
            sf, vm, v0, vp = sturm(g)
            bad = vm - v0 != sf
            hist[e, sf, vm, v0, vp] += 1
            for s in range(2, v):
                t = m * comb(s, 2) - s + 1
                if 1 <= t <= K and abs(k - t) <= 1:
                    threshold_stats[k - t, "tested"] += 1
                    threshold_stats[k - t, "deficit"] += int(bad)
            for i in range(1, e):
                if g[i-1] * g[i+1]:
                    ratio = Fraction(g[i]**2 * i * (e-i),
                                     g[i-1]*g[i+1] * (i+1)*(e-i+1))
                    item = (ratio, (v, m, k, i))
                    if min_newton is None or item < min_newton:
                        min_newton = item

            example = (v, m, k) in {(6, 1, j) for j in (2, 3, 4)} | {(11, 8, 12)}
            if example or (bad and failures == 0):
                assert defining_kernel(ranks, rows) == H
                nsat = sum(ref[(v,)][p] for p in idx)
                print("case", (v,m,k), "saturated types/flats", (len(idx),nsat),
                      "gamma low-first", g, "Sturm", (vm,v0,vp),
                      "defining inversion agrees", flush=True)
                if (v,m,k) == (6,1,3) or bad:
                    print("H low-first", H, flush=True)
                if bad:
                    print("types: Boolean sizes then saturated partitions", list(range(R))+list(idx))
                    print("ranks", ranks, "proper lower multiplicities", rows, flush=True)
            failures += int(bad)

print("grid size", sum(hist.values()), "failures", failures)
print("(gamma degree, square-free degree, V(-inf), V(0), V(+inf)): counts", sorted(hist.items()))
print("proper clique threshold comparisons", sorted(threshold_stats.items()))
print("minimum binomial-normalized Newton ratio and (v,m,k,i)", min_newton)
```
