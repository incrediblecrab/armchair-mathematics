```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np

BITS = 72
D = 1 << BITS
MASK = (1 << 64) - 1

# Labels are in parent-before-child order. The highest surviving vertex is
# always a leaf or an isolate, even after arbitrary vertex deletions.
def leaf_recurrence(par):
    parent_bit = [0 if p < 0 else 1 << p for p in par]
    memo = {0: 1}
    def f(s):
        if s not in memo:
            i = s.bit_length() - 1
            r = s ^ (1 << i)
            b = r & parent_bit[i]
            memo[s] = f(r) + ((f(r ^ b) << 64) if b else 0)
        return memo[s]
    return f

# Digit j is the number of j-matchings. No carry: n <= 51, so even
# the total number of edge subsets is <= 2^50. On a forest,
# chi(x) = sum_j (-1)^j m_j x^(n-2j).
@lru_cache(maxsize=8192)
def scaled_coefficients(z):
    out = []
    while z:
        j = len(out)
        c = (z & MASK) << (2 * BITS * j)
        out.append(-c if j % 2 else c)
        z >>= 64
    return tuple(out)

def sign_at(coeff, numerator_squared):
    acc = coeff[0]
    for c in coeff[1:]:
        acc = acc * numerator_squared + c
    assert acc != 0
    return acc < 0

root_cache = {}
def top_two(par):
    n = len(par)
    f = leaf_recurrence(par)
    full = f((1 << n) - 1)
    if full in root_cache:
        return root_cache[full]
    seq = [scaled_coefficients(f((1 << i) - 1)) for i in range(1, n + 1)]
    # At t=(2j+1)/D > 0 all leading principal minors are nonzero:
    # their characteristic polynomials are monic integral. Jacobi's
    # Sturm count is the negative inertia of tI-A, including multiplicity.
    @lru_cache(None)
    def count(j):
        assert j >= 0
        y = (2*j + 1)**2
        prev = False
        changes = 0
        for p in seq:
            neg = sign_at(p, y)
            changes += neg != prev
            prev = neg
        return changes

    A = np.zeros((n, n))
    for i, p in enumerate(par[1:], 1):
        A[i, p] = A[p, i] = 1
    guesses = np.linalg.eigvalsh(A)[-2:][::-1]  # proposals only
    def locate(rank, guess):
        center = int(guess * D) // 2
        w = 1 << (BITS - 47)
        while True:
            a, b = max(0, center - w), center + w
            na, nb = count(a), count(b)
            if na >= rank > nb:
                break
            w *= 2
        while b - a > 1:
            m = (a + b) // 2
            if na - nb == 1:
                # The Sturm count proved there is one simple root in this
                # interval, so the full characteristic polynomial suffices.
                if sign_at(seq[-1], (2*m + 1)**2) != bool(nb & 1):
                    a = m
                else:
                    b = m
            else:
                nm = count(m)
                if nm >= rank:
                    a, na = m, nm
                else:
                    b, nb = m, nm
        assert count(a) >= rank > count(b)
        return 2*a + 1, 2*b + 1
    roots = tuple(locate(r, x) for r, x in enumerate(guesses, 1))
    root_cache[full] = roots
    return roots

def gap(par):
    (a, b), (c, e) = top_two(par)
    assert a > e
    return a - e, b - c

def comet(n, k):
    ell = n - 2*k
    return [-1] + list(range(ell - 1)) + [0]*k + [ell - 1]*k

@lru_cache(None)
def benchmark(n):
    gs = [gap(comet(n, k)) for k in range((n - 2)//2 + 1)]
    k = min(range(len(gs)), key=lambda i: gs[i][1])
    assert all(i == k or gs[k][1] < g[0] for i, g in enumerate(gs))
    return k, *gs[k]

def connector(G):
    label = {0: 0}
    par = [-1]
    for a, b in nx.dfs_edges(G, source=0):
        label[b] = len(par)
        par.append(label[a])
    return tuple(par)

def cospectral_pairs(par):
    h = len(par)
    adj = [[] for _ in par]
    for i, p in enumerate(par[1:], 1):
        adj[i].append(p)
        adj[p].append(i)
    @lru_cache(None)
    def rooted(v, p):
        return tuple(sorted(rooted(w, v) for w in adj[v] if w != p))
    f = leaf_recurrence(par)
    groups = defaultdict(list)
    for v in range(h):
        groups[f(((1 << h) - 1) ^ (1 << v))].append(v)
    return [(u, v) for vs in groups.values() for u, v in combinations(vs, 2)
            if rooted(u, -1) != rooted(v, -1)]

def attach(par, u, v, d, k):
    out = list(par)
    for t in (u, v):
        for _ in range(d):
            out.append(t)
            t = len(out) - 1
        out.extend([t]*k)
    return out

rows = []
wins = []
unresolved = []
orders = set()
print("D =", D, "; per size: h, unrooted, qualifying K, terminal pairs, attachments", flush=True)
print(1, 1, 0, 0, 0)
for h in range(2, 16):
    trees = qualifying = pairs = tested = 0
    for G in nx.nonisomorphic_trees(h):
        trees += 1
        par = connector(G)
        terminals = cospectral_pairs(par)
        qualifying += bool(terminals)
        pairs += len(terminals)
        for u, v in terminals:
            for d in range(1, 9):
                for k in range(4, 11):
                    n = h + 2*(d + k)
                    if n < 22:
                        continue
                    tested += 1
                    orders.add(n)
                    ck, cl, cu = benchmark(n)
                    tree = attach(par, u, v, d, k)
                    lo, hi = gap(tree)
                    row = (Fraction(lo, cu), Fraction(hi, cl), par, u, v,
                           d, k, n, lo, hi, ck, cl, cu)
                    rows.append(row)
                    if hi < cl:
                        wins.append(row)
                    elif lo <= cu:
                        unresolved.append(row)
    print(h, trees, qualifying, pairs, tested, flush=True)

best_upper = min(r[1] for r in rows)
closest = [r for r in rows if r[0] <= best_upper]
print("orders:", sorted(orders))
print("attachments, strict wins, unresolved, closest-band size:",
      len(rows), len(wins), len(unresolved), len(closest))
for r in (closest[:8] + wins[:8] + unresolved[:4]):
    lb, ub, par, u, v, d, k, n, lo, hi, ck, cl, cu = r
    print("K edges", [(p, i) for i, p in enumerate(par) if p >= 0],
          "u,v,d,k,n", (u, v, d, k, n))
    print("candidate scaled root intervals", top_two(attach(par, u, v, d, k)),
          "scaled gap", (lo, hi))
    print("best comet", (ck, n-2*ck), "scaled root intervals",
          top_two(comet(n, ck)), "scaled gap", (cl, cu))
    print("ratio strictly between", lb, "and", ub, "approx", float(lb))
others = [r[0] for r in rows if r[0] > best_upper]
if others:
    print("next disjoint ratio lower bound:", min(others))
for d in range(1, 9):
    rs = [r for r in rows if r[5] == d]
    print("d, count, min-ratio interval:", d, len(rs),
          float(min(r[0] for r in rs)), float(min(r[1] for r in rs)))
```
