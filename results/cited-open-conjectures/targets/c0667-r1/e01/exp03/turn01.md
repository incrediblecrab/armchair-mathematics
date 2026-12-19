```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import gcd, isqrt

import networkx as nx
import sympy as sp

S = 10**14
UNIT = 256
t = sp.Symbol("t")


def adjacency(G):
    return tuple(sum(1 << w for w in G[v]) for v in range(len(G)))


def characteristic(A):
    # Entry j is the coefficient of x^(m-2j) for the induced m-vertex forest.
    @cache
    def p(mask):
        if not mask:
            return (1,)
        scan = mask
        while scan:
            v = scan & -scan
            scan ^= v
            neighbors = A[v.bit_length() - 1] & mask
            if neighbors.bit_count() <= 1:
                rest = mask ^ v
                a = p(rest)
                if not neighbors:
                    return a
                b = p(rest ^ neighbors)
                c = list(a) + [0] * max(0, len(b) + 1 - len(a))
                for j, value in enumerate(b, 1):
                    c[j] -= value
                return tuple(c)
        raise ValueError("not a forest")
    return p


@cache
def derivatives(p):
    # Integer polynomial S^deg(p) p(z/S) and its successive derivatives.
    row = tuple(c * S**j for j, c in enumerate(p))
    rows = [row]
    while len(row) > 1:
        d = len(row) - 1
        row = tuple(c * (d - j) for j, c in enumerate(row[:-1]))
        rows.append(row)
    return rows


def above(rows, m):
    # Descartes counts roots strictly above m exactly: all roots are real.
    changes = last = 0
    for row in rows:
        v = 0
        for c in row:
            v = v*m + c
        sign = (v > 0) - (v < 0)
        if sign:
            changes += bool(last and last != sign)
            last = sign
    return changes


@cache
def root_cell(p, rank):
    # The rank-th largest squared positive eigenvalue is in ((hi-1)/S, hi/S].
    rows = derivatives(p)
    lo, hi = 0, 32*S
    assert above(rows, lo) >= rank and above(rows, hi) < rank
    while hi - lo > 1:
        mid = (lo + hi)//2
        if above(rows, mid) >= rank:
            lo = mid
        else:
            hi = mid
    return hi


def radius_box(cell):
    # Strict lower and upper bounds for the unsquared root, in units of 1/S.
    return isqrt((cell - 1)*S), isqrt(cell*S) + 1


@cache
def perron_factor(p):
    # p_H(x) = x^(h-2d) p(x^2); p has only positive real roots.
    factors = sp.Poly.from_list(p, t, domain=sp.ZZ).factor_list()[1]
    ranked = sorted((root_cell(f, 1), f) for P, _ in factors
                    for f in [tuple(map(int, P.all_coeffs()))])
    u, f = ranked[-1]
    assert len(ranked) == 1 or ranked[-2][0] < u
    assert above(derivatives(f), u-1) == 1
    return f


groups = defaultdict(lambda: defaultdict(list))
for h in range(6, 15):
    count = 0
    for G in nx.nonisomorphic_trees(h):
        A = adjacency(G)
        p = characteristic(A)((1 << h) - 1)
        groups[perron_factor(p)][h].append((A, p))
        count += 1
    print("branch order, trees:", h, count, flush=True)

pairs = defaultdict(list)
for f, by_order in groups.items():
    for h, j in combinations(sorted(by_order), 2):
        if 1 + h + j >= 21:
            pairs[1+h+j].append((f, h, j))

comets = {}
benchmark = {}
for n in sorted(pairs):
    data = []
    for k in range((n-2)//2 + 1):
        ell = n - 2*k
        G = nx.path_graph(ell)
        G.add_edges_from((0, v) for v in range(ell, ell+k))
        G.add_edges_from((ell-1, v) for v in range(ell+k, n))
        p = characteristic(adjacency(G))((1 << n) - 1)
        a, b = radius_box(root_cell(p, 1))
        c, d = radius_box(root_cell(p, 2))
        data.append((k, a-d, b-c))
    comets[n] = data
    benchmark[n] = min(v for _, v, _ in data), min(w for _, _, w in data)
    assert benchmark[n][0] > 0


@cache
def responses(f, h):
    # Equal polynomial pairs give identical responses; retain a concrete root.
    result = {}
    mask = (1 << h) - 1
    for A, p in groups[f][h]:
        cp = characteristic(A)
        for v in range(h):
            pd = cp(mask ^ (1 << v))
            result.setdefault((p, pd), (A, v))
    return result


@cache
def trial(n, j, upper):
    # Is there a positive Schur sign at the indicated rational test point?
    for f, h, k in pairs[n]:
        rb = radius_box(root_cell(f, 1))
        m = UNIT*rb[upper] + j*benchmark[n][upper]
        q = UNIT*S
        divisor = gcd(m, q)
        m, q = m//divisor, q//divisor
        assert m*S > rb[1]*q

        @cache
        def homogeneous(order, p):
            # q^order p_forest(m/q), evaluated without rounding.
            z = power = 1
            for c in p[1:]:
                power *= q*q
                z = z*m*m + c*power
            return z * m**(order - 2*(len(p)-1))

        def least_response(order):
            best = None
            for (p, pd), (A, v) in responses(f, order).items():
                num = q*homogeneous(order-1, pd)
                den = homogeneous(order, p)
                assert num > 0 and den > 0
                if best is None or num*best[1] < best[0]*den:
                    best = (num, den, A, v, p, pd)
            return best

        L, R = least_response(h), least_response(k)
        numerator = m*L[1]*R[1] - q*(L[0]*R[1] + R[0]*L[1])
        if numerator > 0:
            return f, m, q, L, R, numerator, q*L[1]*R[1]
    return None


def first_hit(n, upper, top):
    lo, hi = 0, top
    while hi-lo > 1:
        mid = (hi+lo)//2
        if trial(n, mid, upper) is None:
            lo = mid
        else:
            hi = mid
    return hi


def show_witness(n, w):
    f, m, q, L, R, numerator, denominator = w
    print("n:", n, "factor of r^2 (descending):", f,
          "r^2 cell upper numerator:", root_cell(f, 1), "grid:", S)
    for _, _, A, v, p, pd in (L, R):
        edges = [(i, j) for i, mask in enumerate(A)
                 for j in range(i+1, len(A)) if mask & (1 << j)]
        print("branch order, edges, attachment:", len(A), edges, v)
        print("characteristic and root-deleted coefficients:", p, pd)
    print("x =", m, "/", q, "F(x) =", sp.Rational(numerator, denominator))


print("Comet bounds are in units of 1/", S,
      "; ratio bounds are in units of 1/", UNIT, sep="")
examples = []
for n in range(21, 29):
    if not pairs[n]:
        print("n:", n, "no unequal-order resonances")
        continue
    unrooted = sum(len(groups[f][h])*len(groups[f][k]) for f,h,k in pairs[n])
    rooted = sum(h*k*len(groups[f][h])*len(groups[f][k]) for f,h,k in pairs[n])
    win = trial(n, UNIT, False)
    possible = trial(n, UNIT, True)
    top = UNIT
    while trial(n, top, False) is None:
        top *= 2
    low = first_hit(n, True, top)-1
    high = first_hit(n, False, top)
    ks = [k for k, a, _ in comets[n] if a < benchmark[n][1]]
    print("n:", n, "factor/order buckets:", len(pairs[n]),
          "unrooted pairs:", unrooted, "vertex-pair choices:", rooted,
          "best comet k:", ks, "comet gap bounds:", benchmark[n],
          "best resonance/comet ratio bounds:", (low, high),
          "decision:", "WIN" if win else "EXCLUDED" if possible is None else "UNRESOLVED",
          flush=True)
    if win:
        show_witness(n, win)
        print("all comet (k, gap lower, gap upper):", comets[n])
    examples.append((high, n, low))

if examples:
    high, n, low = min(examples)
    print("Witness for smallest certified ratio upper bound:", high, "/", UNIT)
    show_witness(n, trial(n, high, False))
```
