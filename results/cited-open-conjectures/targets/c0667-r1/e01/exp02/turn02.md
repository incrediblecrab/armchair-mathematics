```python
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
import networkx as nx
import numpy as np
import sympy as sp

# Classify the previously counted survivors and identify the closest genuine
# spectral-center edge. Floating point only nominates objects; each survivor
# is certified exactly, and the counts must match the exhaustive first pass.
x = sp.Symbol("x")
eps = sp.Rational(1, 10**32)
expected = {21: 18, 22: 7, 23: 10, 24: 6, 25: 13, 26: 0}

@cache
def cp(G, deleted=None):
    M = sp.zeros(len(G))
    for u, v in G.edges():
        M[u, v] = M[v, u] = 1
    if deleted is not None:
        M = M.minor_submatrix(deleted, deleted)
    return sp.Poly.from_list(M.charpoly().all_coeffs(), x, domain=sp.ZZ)

@cache
def top(P):
    roots = []
    for I, multiplicity in reversed(P.intervals(eps=eps)):
        roots.extend([I] * multiplicity)
        if len(roots) >= 2:
            return tuple(roots[:2])
    raise AssertionError(P)

def gap(P):
    (a, b), (c, d) = top(P)
    return a-d, b-c

def evaluate(P, I):
    l, r = I
    assert l > 0
    a = b = 0
    for z in P.all_coeffs():
        a = a*(l if a >= 0 else r) + z
        b = b*(r if b >= 0 else l) + z
    return a, b

@cache
def mass(G, v):
    P = cp(G)
    I = top(P)[0]
    a, b = evaluate(cp(G, v), I)
    c, d = evaluate(P.diff(), I)
    assert a > 0 and c > 0
    return a/d, b/c

def common(P, I, Q, J):
    a, b = max(I[0], J[0]), min(I[1], J[1])
    if a > b:
        return False
    f = P.gcd(Q).sqf_part()
    return f.eval(a)*f.eval(b) <= 0

def comet(n, k):
    ell = n-2*k
    G = nx.path_graph(ell)
    for i in range(k):
        G.add_edge(0, ell+i)
        G.add_edge(ell-1, ell+k+i)
    return G

def rooted_code(G, v, parent=-1):
    return "(" + "".join(sorted(rooted_code(G, w, v) for w in G[v] if w != parent)) + ")"

def outward(I, scale=10**12):
    return int(sp.floor(I[0]*scale)), int(sp.ceiling(I[1]*scale))

trees = {}
for h in range(8, 14):
    group = []
    for H in nx.nonisomorphic_trees(h):
        w, V = np.linalg.eigh(nx.to_numpy_array(H, nodelist=range(h)))
        group.append((w[-1], abs(V[:, -1]), H))
    trees[h] = sorted(group, key=lambda row: row[0])

all_centers = []
for n in range(21, 27):
    U = sp.Rational(1, 2**(n-12))
    uf = float(U)
    comets = [comet(n, k) for k in range((n-2)//2+1)]
    best = cp(comets[5])
    bestgap = gap(best)
    counts, ties = Counter(), Counter()
    seen, noncomets, centers = set(), [], []
    for h in range(8, 14):
        j = n-h
        if not h <= j <= 13:
            continue
        right = trees[j]
        keys = [z[0] for z in right]
        for i, (r, A, H) in enumerate(trees[h]):
            first = bisect_left(keys, r-uf-1e-12)
            last = bisect_right(keys, r+uf+1e-12)
            for ii in range(max(first, i+1 if h == j else 0), last):
                s, B, J = right[ii]
                if abs(r-s) < 1e-13:
                    continue
                for a0, b0 in zip(*np.where(A[:, None]*B[None, :] < uf+1e-13)):
                    a, b = int(a0), int(b0)
                    P, Q = cp(H), cp(J)
                    I, K = top(P)[0], top(Q)[0]
                    assert max(I[0]-K[1], K[0]-I[1]) > 0
                    assert max(I[1]-K[0], K[1]-I[0]) < U
                    assert mass(H, a)[1]*mass(J, b)[1] < U**2
                    F = P*Q - cp(H, a)*cp(J, b)
                    assert F not in seen
                    seen.add(F)
                    T = nx.Graph()
                    T.add_edges_from(H.edges())
                    T.add_edges_from((h+v, h+w) for v, w in J.edges())
                    T.add_edge(a, h+b)
                    assert cp(T) == F
                    ks = tuple(k for k, C in enumerate(comets) if nx.is_isomorphic(T, C))
                    label = "best comet" if 5 in ks else "other comet" if ks else "noncomet"
                    counts[label] += 1
                    g = gap(F)
                    if g[0] <= bestgap[1]:
                        assert all(common(F, z, best, t) for z, t in zip(top(F), top(best)))
                        ties[label] += 1
                    beta = top(F)[1]
                    small, L = (P, I) if I[0] < K[0] else (Q, K)
                    center = beta[1] < L[0]
                    if not center and beta[0] <= L[1]:
                        assert common(F, beta, small, L)
                    rec = (g, n, h, H, a, J, b, F, bestgap)
                    if not ks:
                        noncomets.append(rec)
                    if center:
                        centers.append(rec)
                        all_centers.append(rec)
    assert sum(counts.values()) == expected[n]
    print(n, "survivors by shape", dict(counts), "ties by shape", dict(ties),
          "strict-center gaps * 10^12", sorted(outward(z[0]) for z in centers),
          "least noncomet gap * 10^12",
          outward(min(noncomets, key=lambda z: z[0][0])[0]) if noncomets else None,
          flush=True)

assert len(all_centers) == 8
def ratio(z):
    g, bestgap = z[0], z[-1]
    return g[0]/bestgap[1], g[1]/bestgap[0]

winner = min(all_centers, key=lambda z: ratio(z)[0])
assert all(z is winner or ratio(winner)[1] < ratio(z)[0] for z in all_centers)
g, n, h, H, a, J, b, F, bestgap = winner
print("closest strict-center join relative to its order's optimum comet:",
      "n", n, "ratio * 10^12", outward(ratio(winner)),
      "gap * 10^12", outward(g), "comet gap * 10^12", outward(bestgap))
print("rooted branch codes:", rooted_code(H, a), rooted_code(J, b))
print("branch edges and attachment vertices:",
      sorted(tuple(sorted(e)) for e in H.edges()), a,
      sorted(tuple(sorted(e)) for e in J.edges()), b)
print("joined characteristic polynomial:", sp.factor(F.as_expr()))
print("lambda1, lambda2, r_H, r_J enclosures, all * 10^12:",
      [outward(I) for I in (*top(F), top(cp(H))[0], top(cp(J))[0])])
```
