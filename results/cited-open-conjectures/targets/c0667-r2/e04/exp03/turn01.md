```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import combinations
from math import comb
from fractions import Fraction
import numpy as np
import networkx as nx
import sympy as sp

D = 1 << 40

def compositions(s):
    bars = np.array(list(combinations(range(s + 7), 7)), dtype=np.int16)
    cuts = np.empty((len(bars), 9), dtype=np.int16)
    cuts[:, 0], cuts[:, 1:-1], cuts[:, -1] = -1, bars, s + 7
    a = np.diff(cuts, axis=1) - 1
    assert len(a) == comb(s + 7, 7) and np.all(a.sum(axis=1) == s)
    return a

def orbit_reps(a, perms):
    # Base 16 is injective: every allocation entry is at most 12.
    key = 16 ** np.arange(7, -1, -1, dtype=np.int64)
    code = a @ key
    keep = np.ones(len(a), dtype=bool)
    fixed = 0
    for p in perms:
        image = a @ key[p]
        keep &= code <= image
        fixed += int(np.count_nonzero(code == image))
    reps = a[keep]
    assert len(reps) * len(perms) == fixed  # independent Burnside count
    return reps

def elimination_order(G):
    return [(v, u) for u, v in reversed(list(nx.bfs_edges(G, 0)))]

def gap_box(weights, order, hints, gram):
    # For Gram matrices count above (t/D)^2; for adjacency count above t/D.
    # An odd t gives a nonintegral rational shift. Neither the matrix nor
    # any integer principal submatrix can have that shift as an eigenvalue.
    q = D * D if gram else D
    q2 = q * q
    diagonal = [q * int(w) for w in weights]

    def count(t):
        assert t > 0 and t % 2 == 1
        z = t * t if gram else t
        num = [z - w for w in diagonal]
        den = [1] * len(num)
        neg = 0
        for v, u in order:
            x, y = num[v], den[v]
            neg += (x < 0) != (y < 0)
            # Subtract q^2/(x/y) from the parent's current pivot.
            num[u], den[u] = num[u]*x - q2*den[u]*y, den[u]*x
        return neg + ((num[0] < 0) != (den[0] < 0))

    def bracket(rank, hint):
        lo = 2 * (int(float(hint) * D) // 2) - 1
        hi = lo + 4
        if lo > 0 and count(lo) >= rank > count(hi):
            return lo, hi
        # A floating-point hint is never used to discard an allocation.
        lo, hi = 1, 64*D + 1
        assert count(lo) >= rank > count(hi)
        while hi - lo > 2:
            mid = lo + 2 * ((hi - lo) // 4)
            if count(mid) >= rank:
                lo = mid
            else:
                hi = mid
        return lo, hi

    r1 = bracket(1, hints[-1])
    r2 = bracket(2, hints[-2])
    return r1[0] - r2[1], r1[1] - r2[0], r1, r2

def comet(n, k):
    ell = n - 2*k
    G = nx.path_graph(ell)
    G.add_edges_from((0, ell+i) for i in range(k))
    G.add_edges_from((ell-1, ell+k+i) for i in range(k))
    return G

def adjacency(G):
    return nx.to_numpy_array(G, nodelist=range(len(G)), dtype=np.int64)

skeletons = []
all_s = list(nx.nonisomorphic_trees(8))
assert len(all_s) == 23
for S in all_s:
    if sum(d >= 3 for _, d in S.degree()) < 2:
        continue
    perms = [np.array([p[i] for i in range(8)])
             for p in nx.algorithms.isomorphism.GraphMatcher(S, S).isomorphisms_iter()]
    skeletons.append((S, perms))

print("D =", D, "qualifying skeletons =", len(skeletons), flush=True)
for n in (25, 26, 27):
    a0 = compositions(n - 15)
    pool, outside, counts = [], [], []
    for sid, (S, perms) in enumerate(skeletons):
        a = orbit_reps(a0, perms)
        counts.append(len(a))
        adj = adjacency(S)
        deg = adj.sum(axis=1)
        order = elimination_order(S)
        bounds = np.empty((len(a), 2), dtype=np.int64)
        for start in range(0, len(a), 2048):
            w = a[start:start+2048] + deg
            m = np.broadcast_to(adj, (len(w), 8, 8)).copy()
            m[:, np.arange(8), np.arange(8)] = w
            hints = np.sqrt(np.linalg.eigvalsh(m)[:, -2:])
            for i, (wi, h) in enumerate(zip(w.tolist(), hints)):
                bounds[start+i] = gap_box(wi, order, h, True)[:2]
        cap = int(bounds[:, 1].min())
        hits = bounds[:, 0] <= cap
        if np.any(~hits):
            outside.append(int(bounds[~hits, 0].min()))
        for i in np.flatnonzero(hits):
            pool.append((int(bounds[i, 0]), int(bounds[i, 1]), sid,
                         tuple(map(int, a[i]))))

    cap = min(row[1] for row in pool)
    finalists = [row for row in pool if row[0] <= cap]
    outside.extend(row[0] for row in pool if row[0] > cap)
    sector_lo = min(row[0] for row in finalists)
    print("\nn =", n, "raw =", len(a0)*len(skeletons),
          "orbits =", sum(counts), "orbits by skeleton =", counts)
    print("sector minimum: lower <", (sector_lo, cap),
          "in units 1/D; every nonfinalist has D*g >", min(outside))
    for lo, hi, sid, a in finalists:
        S = skeletons[sid][0]
        M = adjacency(S)
        w = M.sum(axis=1) + a
        M[np.diag_indices(8)] = w
        box = gap_box(w, elimination_order(S),
                      np.sqrt(np.linalg.eigvalsh(M)[-2:]), True)
        edges = sorted(tuple(sorted(e)) for e in S.edges())
        poly = sp.Matrix(M.tolist()).charpoly().all_coeffs()
        print("sector finalist: edges =", edges, "a[0:8] =", a,
              "Gram charpoly descending =", poly,
              "(gap_lo,gap_hi,lambda1_box,lambda2_box) =", box)

    comets = []
    for k in range((n-2)//2 + 1):
        G = comet(n, k)
        box = gap_box([0]*n, elimination_order(G),
                      np.linalg.eigvalsh(adjacency(G))[-2:], False)
        comets.append((k, box))
    c_hi = min(b[1] for _, b in comets)
    c_lo = min(b[0] for _, b in comets)
    print("comet finalists (k, exact boxes) =",
          [(k, b) for k, b in comets if b[0] <= c_hi])
    print("all other comets have D*g >",
          min(b[0] for _, b in comets if b[0] > c_hi))
    assert c_lo > 0
    lower, upper = Fraction(sector_lo, c_hi), Fraction(cap, c_lo)
    print("sector-min / comet-min strictly between", lower, "and", upper,
          "; decimal guides =", float(lower), float(upper), flush=True)
```
