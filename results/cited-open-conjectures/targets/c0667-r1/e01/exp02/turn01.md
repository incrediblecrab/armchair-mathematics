```python
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
import networkx as nx
import sympy as sp

BITS = 96
D = 1 << BITS
x = sp.Symbol("x")

# All polynomial tuples are monic, in descending order, except derivatives.
def forest_polys(G, deletions=False):
    n = len(G)
    adj = [sum(1 << w for w in G[v]) for v in range(n)]
    full = (1 << n) - 1

    @cache
    def p(mask):
        if not mask:
            return (1,)
        todo = mask
        while todo:
            v = todo & -todo
            nbr = adj[v.bit_length() - 1] & mask
            if nbr.bit_count() <= 1:
                break
            todo ^= v
        assert todo
        rem = mask ^ v
        ans = list(p(rem)) + [0]
        if nbr:
            for i, c in enumerate(p(rem ^ nbr), 2):
                ans[i] -= c
        return tuple(ans)

    whole = p(full)
    minors = tuple(p(full ^ (1 << v)) for v in range(n)) if deletions else ()
    p.cache_clear()
    return whole, minors

def derivative(p):
    return tuple(c * (len(p) - 1 - i) for i, c in enumerate(p[:-1]))

def ev(p, t):
    # D^deg(p) * p(t/D)
    z = p[0]
    for i, c in enumerate(p[1:], 1):
        z = z*t + (c << (BITS*i))
    return z

def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))

@cache
def root(p, k):
    # Descartes is exact for a real-rooted polynomial. At t/D the signs
    # of the successive derivatives give the coefficient signs after shifting.
    derivs = [p]
    while len(derivs[-1]) > 1:
        derivs.append(derivative(derivs[-1]))
    lo, hi = 0, len(p)*D
    above_lo = variations([c > 0 for c in p if c])
    ge_hi = 0
    assert 1 <= k <= above_lo
    while hi-lo > 1:
        m = (lo+hi)//2
        if above_lo == k and ge_hi == k-1:
            z = ev(p, m)
            if not z:
                return m, m
            if (z < 0) == bool(k % 2):
                lo = m
            else:
                hi = m
        else:
            vals = [ev(f, m) for f in derivs]
            above = variations([z > 0 for z in vals if z])
            mult = next(i for i, z in enumerate(vals) if z)
            if above >= k:
                lo, above_lo = m, above
            elif above+mult >= k:
                return m, m
            else:
                hi, ge_hi = m, above+mult
    assert above_lo == k and ge_hi == k-1
    return lo, hi

@cache
def common_factor(p, q):
    a, b = (sp.Poly.from_list(f, x, domain=sp.ZZ) for f in (p, q))
    return tuple(map(int, a.gcd(b).sqf_part().all_coeffs()))

def same_root(p, I, q, J):
    lo, hi = max(I[0], J[0]), min(I[1], J[1])
    if lo > hi:
        return False
    if p == q and I == J:
        return True
    f = common_factor(p, q)
    return ev(f, lo)*ev(f, hi) <= 0

def interval_eval(p, I):
    lo, hi = I
    a = b = p[0]
    for i, c in enumerate(p[1:], 1):
        h = c << (BITS*i)
        a = a*(lo if a >= 0 else hi) + h
        b = b*(hi if b >= 0 else lo) + h
    return a, b

@cache
def mass(p, q):
    I = root(p, 1)
    a, b = interval_eval(q, I)
    c, d = interval_eval(derivative(p), I)
    assert a > 0 and c > 0
    return a*D//d, -((-b*D)//c)

def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i+j] += a*b
    return out

@cache
def joined(p, q, s, t):
    out = mul(p, s)
    for i, c in enumerate(mul(q, t), 2):
        out[i] -= c
    return tuple(out)

@cache
def gap(p):
    a, b = root(p, 1), root(p, 2)
    return a[0]-b[1], a[1]-b[0]

def compare(p, q):
    a, b = gap(p), gap(q)
    if a[1] < b[0]:
        return -1
    if b[1] < a[0]:
        return 1
    assert all(same_root(p, root(p, k), q, root(q, k)) for k in (1, 2)), (
        "unresolved gap comparison", p, q, a, b)
    return 0

def printable(I):
    # Outward rounding; printed intervals are in units of 10^-12.
    return I[0]*10**12//D, -((-I[1]*10**12)//D)

trees = {}
for h in range(8, 14):
    group = []
    for G in nx.nonisomorphic_trees(h):
        p, minors = forest_polys(G, True)
        I = root(p, 1)
        marked = [(v, q, *mass(p, q)) for v, q in enumerate(minors)]
        group.append((I, p, marked, tuple(sorted(G.edges()))))
    trees[h] = sorted(group, key=lambda e: e[0])
print("unrooted trees by branch order:", {h: len(v) for h, v in trees.items()}, flush=True)

for n in range(21, 27):
    comets = []
    for k in range((n-2)//2+1):
        ell = n-2*k
        G = nx.path_graph(ell)
        for i in range(k):
            G.add_edge(0, ell+i)
            G.add_edge(ell-1, ell+k+i)
        comets.append(forest_polys(G)[0])
    best = comets[0]
    for p in comets[1:]:
        if compare(p, best) < 0:
            best = p
    best_ks = [k for k, p in enumerate(comets) if compare(p, best) == 0]

    U = D >> (n-12)
    near = 0
    outcomes = Counter()
    center_outcomes = Counter()
    witnesses = {}
    for h in range(8, 14):
        j = n-h
        if not h <= j <= 13:
            continue
        right = trees[j]
        keys = [z[0][0] for z in right]
        for i, (I, p, A, E) in enumerate(trees[h]):
            first = bisect_left(keys, I[0]-U-1)
            last = bisect_right(keys, I[1]+U+1)
            for ii in range(max(first, i+1 if h == j else 0), last):
                J, s, B, F = right[ii]
                delta_lo = max(0, I[0]-J[1], J[0]-I[1])
                delta_hi = max(I[1]-J[0], J[1]-I[0])
                if delta_lo >= U:
                    continue
                if delta_lo == 0 and same_root(p, I, s, J):
                    continue
                assert 0 < delta_lo and delta_hi < U, ("unresolved radius filter", I, J)
                near += 1
                for a, q, al, au in A:
                    for b, t, bl, bu in B:
                        if al*bl >= U*U:
                            continue
                        assert au*bu < U*U, ("unresolved coupling filter", p, q, s, t)
                        f = joined(p, q, s, t)
                        cmp = compare(f, best)
                        outcomes[cmp] += 1
                        beta = root(f, 2)
                        small, K = (p, I) if I[0] < J[0] else (s, J)
                        if beta[1] < K[0]:
                            center_outcomes[cmp] += 1
                        elif beta[0] <= K[1]:
                            assert same_root(f, beta, small, K)
                        witnesses.setdefault(f, (h, E, a, j, F, b))

    print("n", n, "best comet k", best_ks, "gap * 10^12 in", printable(gap(best)),
          "unequal-radius pairs passing mismatch", near,
          "marked joins passing both", sum(outcomes.values()),
          "distinct joined polynomials", len(witnesses),
          "(win,tie,loss)", tuple(outcomes[c] for c in (-1, 0, 1)),
          "of which strict center", tuple(center_outcomes[c] for c in (-1, 0, 1)), flush=True)
    for label, sign in (("WIN", -1), ("closest strict loss", 1)):
        subset = [f for f in witnesses if compare(f, best) == sign]
        if not subset:
            continue
        f = subset[0]
        for other in subset[1:]:
            if compare(other, f) < 0:
                f = other
        print(label, "gap * 10^12 in", printable(gap(f)),
              "(order H, edges H, a, order J, edges J, b)", witnesses[f])
        if sign == -1:
            print("joined polynomial descending", f,
                  "top two root intervals / 2^96", root(f, 1), root(f, 2),
                  "all comet gap intervals / 2^96 by k", [gap(v) for v in comets])
```
