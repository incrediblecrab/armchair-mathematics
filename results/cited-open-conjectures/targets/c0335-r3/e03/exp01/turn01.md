```python
import itertools
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import networkx as nx
import numpy as np

S = 1000
DEGREES = range(4, 8)

def layout(H, colors):
    # Root at the center (or the unordered pair of centers). Within each
    # equal-shape sibling group, require nondecreasing preorder color strings.
    def branch(i, parent):
        children = sorted((branch(j, i) for j in H[i] if j != parent),
                          key=lambda t: (t[0], t[1]))
        shape = tuple(t[0] for t in children)
        digits = (colors[i],) + tuple(x for t in children for x in t[1])
        return shape, digits, i, children

    centers = nx.center(H)
    if len(centers) == 1:
        forest = [branch(centers[0], None)]
    else:
        a, b = centers
        forest = sorted([branch(a, b), branch(b, a)], key=lambda t: (t[0], t[1]))
    order, tests = [], []

    def visit(group):
        last_shape = None
        for shape, digits, i, children in group:
            start = len(order)
            order.append(i)
            visit(children)
            if shape == last_shape:
                tests.append((previous, start, len(digits)))
            last_shape, previous = shape, start

    visit(forest)
    return tuple(t[0] for t in forest), order, tests

def encode(digits):
    a = 0
    for d in digits:
        a = 8*a + int(d)
    return a

def distances(H, order):
    return np.array([[nx.shortest_path_length(H, i, j) for j in order]
                     for i in order], dtype=np.int64)

def quotient(M, L):
    J = np.flatnonzero(L)
    return np.block([[M, (M[:, J] + 1)*L[J]],
                     [M[J, :] + 1, (M[np.ix_(J, J)] + 2)*L[J]
                                    - 2*np.eye(len(J), dtype=np.int64)]]).astype(object)

def bounds(Q, m=48):
    x = np.ones(Q.shape[0], dtype=object)
    for _ in range(m):
        x = Q @ x
    ratios = [Fraction(int(a), int(b)) for a, b in zip(Q @ x, x)]
    return min(ratios), max(ratios)

def ceil(x):
    return -((-x.numerator)//x.denominator)

def box(interval, s=10**12):
    a, b = interval
    return (int(a*s//1), ceil(b*s), s)

def complete_core(D, k):
    H = nx.Graph()
    H.add_nodes_from(range(k))
    H.add_edges_from((0 if j <= D else 1+(j-D-1)//(D-1), j) for j in range(1, k))
    return H

C = {}
seed_gap = {}
for D in DEGREES:
    for k in range(2, 13):
        H = complete_core(D, k)
        M = distances(H, range(k))
        deg = np.array([H.degree(i) for i in range(k)])
        for r in range(D-1):
            ds = [0]*(k-1) + [r]
            shape, order, _ = layout(H, ds)
            Q = quotient(M, D-deg-np.array(ds))
            C[D, k, r] = (shape, encode(ds[i] for i in order), Q, bounds(Q))
    # A feasible ranking threshold, not an assumed runner-up: on the star
    # core put deficits 1,1 on two tips instead of 2 on one tip.
    k = D+1
    H = complete_core(D, k)
    M = distances(H, range(k))
    L = np.array([D-H.degree(i)-int(i in (1, 2)) for i in range(k)])
    lo, hi = bounds(quotient(M, L))
    clo, chi = C[D, k, 2][3]
    assert lo > chi
    seed_gap[D] = hi-clo

cut = {p: ceil(S*(v[3][1]+seed_gap[p[0]])) for p, v in C.items()}
assert max(cut.values()) < S*1000

def assignments(k):
    rows = []
    for r in range(6):
        for sites in itertools.combinations_with_replacement(range(k), r):
            v = [0]*k
            for i in sites:
                v[i] += 1
            rows.append(v)
    A = np.array(rows, dtype=np.int64)
    weights = np.array([8**i for i in reversed(range(k))], dtype=np.int64)
    return A, A.sum(axis=1), A @ weights

@lru_cache(None)
def largest_root(rows):
    import sympy as sp
    p = sp.Poly(sp.Matrix(rows).charpoly().as_expr())
    return p.real_roots()[-1]

def root(Q):
    return largest_root(tuple(tuple(map(int, row)) for row in Q))

totals, comparators, screens = Counter(), Counter(), Counter()
shortlist = {D: [] for D in DEGREES}
nonlosses = []

for k in range(2, 13):
    A, R, codes = assignments(k)
    for H in nx.nonisomorphic_trees(k):
        shape, order, tests = layout(H, [0]*k)
        canonical = np.ones(len(A), dtype=bool)
        for a, b, length in tests:
            mask = 8**length-1
            left = (codes >> (3*(k-a-length))) & mask
            right = (codes >> (3*(k-b-length))) & mask
            canonical &= left <= right
        deg = np.array([H.degree(i) for i in order], dtype=np.int64)
        M = distances(H, order)
        edges = tuple((i, j) for i in range(k) for j in range(i) if M[i, j] == 1)
        for D in DEGREES:
            valid = (canonical & (R <= D-2) & (A.min(axis=1) == 0)
                     & (A <= D-np.maximum(2, deg)).all(axis=1))
            for r in range(D-1):
                cshape, ccode = C[D, k, r][:2]
                if shape == cshape:
                    same = valid & (codes == ccode)
                    comparators[D, k, r] += int(same.sum())
                    valid &= ~same
            ids = np.flatnonzero(valid)
            if not len(ids):
                continue
            for r, count in enumerate(np.bincount(R[ids])):
                totals[D, k, r] += int(count)
            L = D-deg-A[ids]
            threshold = np.array([cut[D, k, r] for r in range(D-1)])[R[ids], None]
            x = np.ones_like(L)
            z = np.ones_like(L)
            # x: core coordinates; z: common coordinate of leaves at a parent.
            # Up to Q^5, all cross-products fit int64:
            # S*(74*13)^5 < 2^63, and max(threshold)*(74*13)^4 < 2^63.
            for m in range(5):
                leafmass = L*z
                mass = x+leafmass
                y = mass @ M + leafmass.sum(axis=1, keepdims=True)
                w = y + mass.sum(axis=1, keepdims=True)-2*z
                above = ((S*y > threshold*x).all(axis=1)
                         & ((L == 0) | (S*w > threshold*z)).all(axis=1))
                screens[D, m] += int(above.sum())
                keep = ~above
                ids, L, threshold = ids[keep], L[keep], threshold[keep]
                x, z = y[keep], w[keep]
                if not len(ids):
                    break
            for t, idx in enumerate(ids):
                r = int(R[idx])
                Q = quotient(M, L[t])
                v = np.concatenate((x[t], z[t, L[t] > 0])).astype(object)
                h = int(threshold[t, 0])
                for m in range(5, 49):
                    u = Q @ v
                    if (S*u > h*v).all():
                        screens[D, m] += 1
                        break
                    if m == 48:
                        ratios = [Fraction(int(a), int(b)) for a, b in zip(u, v)]
                        ti = min(ratios), max(ratios)
                        ci = C[D, k, r][3]
                        gap = ti[0]-ci[1], ti[1]-ci[0]
                        desc = (D, k, r, 2+k*(D-1)-r, edges, tuple(map(int, A[idx])))
                        record = (gap, desc, ti, ci, Q)
                        shortlist[D].append(record)
                        if gap[0] <= 0:
                            if gap[1] < 0:
                                nonlosses.append(("WIN", desc, box(ti), box(ci)))
                            else:
                                rt, rc = root(Q), root(C[D, k, r][2])
                                if rt <= rc:
                                    nonlosses.append(("TIE" if rt == rc else "WIN",
                                                      desc, str(rt), str(rc)))
                    v = u
    assert all(comparators[D, k, r] == 1 for D in DEGREES for r in range(D-1))
    print("k", k, "nonisomorphic rivals for D=4,5,6,7:",
          [sum(totals[D, k, r] for r in range(D-1)) for D in DEGREES], flush=True)

def closest(records):
    ceiling = min(rec[0][1] for rec in records)
    possible = [rec for rec in records if rec[0][0] <= ceiling]
    if len(possible) == 1:
        return possible
    def algebraic_gap(rec):
        D, k, r = rec[1][:3]
        return root(rec[4])-root(C[D, k, r][2])
    import sympy as sp
    best, ties = possible[0], [possible[0]]
    for rec in possible[1:]:
        sign = sp.sign(algebraic_gap(rec)-algebraic_gap(best))
        if sign == -1:
            best, ties = rec, [rec]
        elif sign == 0:
            ties.append(rec)
        else:
            assert sign == 1, sign
    return ties

print("nonlosses", nonlosses)
leaders = []
for D in DEGREES:
    number = sum(v for (d, k, r), v in totals.items() if d == D)
    excluded = sum(v for (d, m), v in screens.items() if d == D)
    assert number == excluded + len(shortlist[D])
    print("D", D, "rivals", number, "screened above seeded cutoff", excluded,
          "retained", len(shortlist[D]), "seed gap upper (ceil /1e12)",
          ceil(seed_gap[D]*10**12))
    best = closest(shortlist[D])
    leaders.extend(best)
    for gap, desc, ti, ci, _ in best:
        print("degree closest: (D,k,r,n,core edges,deficits)", desc,
              "C interval", box(ci), "rival interval", box(ti), "gap interval", box(gap))
print("global closest", [(rec[1], box(rec[0])) for rec in closest(leaders)])
```
