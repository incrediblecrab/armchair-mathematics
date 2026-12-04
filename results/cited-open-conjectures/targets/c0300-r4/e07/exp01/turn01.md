```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from shutil import which
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
print("plantri available:", which("plantri"), flush=True)

def edge(a, b):
    return tuple(sorted((a, b)))

def cofacial_pairs(G):
    planar, emb = nx.check_planarity(G)
    assert planar
    seen, pairs = set(), set()
    for a in G:
        for b in G[a]:
            if (a, b) in seen:
                continue
            face = emb.traverse_face(a, b, seen)
            edges = [edge(face[i-1], x) for i, x in enumerate(face)]
            for e, f in combinations(edges, 2):
                if not set(e).intersection(f):
                    pairs.add(tuple(sorted((e, f))))
    return pairs

def expand(H, e, f, join):
    G = H.copy()
    u, v = len(H), len(H) + 1
    G.remove_edge(*e)
    if e == f:
        assert not join
        G.add_edges_from([(e[0], u), (u, v), (v, e[1])])
    else:
        G.remove_edge(*f)
        G.add_edges_from([(e[0], u), (u, e[1]), (f[0], v), (v, f[1])])
        if join:
            G.add_edge(u, v)
    return G

def cubic_key(G, emb):
    # A 3-connected planar graph has a unique spherical embedding up to reflection.
    rot = [list(emb.neighbors_cw_order(v)) for v in range(len(G))]
    best = None
    for root in G:
        for first in rot[root]:
            for direction in (1, -1):
                order, anchor, label, code = [root], [first], {root: 0}, []
                for i, v in enumerate(order):
                    j = rot[v].index(anchor[i])
                    for k in range(3):
                        x = rot[v][(j + direction*k) % 3]
                        if x not in label:
                            label[x] = len(order)
                            order.append(x)
                            anchor.append(v)
                        code.append(label[x])
                s = bytes(code)
                if best is None or s < best:
                    best = s
    return best

def chosen_edge(G):
    # Prefer cubic endpoints on as many pentagons as possible; break ties by label.
    def score(e):
        u, v = e
        pentagons = sum(
            len((set(G[a]) & set(G[b])) - {u, v})
            for a in G[u] if a != v for b in G[v] if b != u and a != b
        )
        return (min(G.degree(u), G.degree(v)), pentagons, -u, -v)
    return max((edge(a, b) for a, b in G.edges), key=score)

def integer_scale(values):
    q = [F(float(x)).limit_denominator(10**7) for x in values]
    d = lcm(*(x.denominator for x in q))
    z = [int(x*d) for x in q]
    g = gcd(*z)
    assert g > 0 and min(z) >= 0
    return [x//g for x in z]

def exact_test(G):
    n = len(G)
    u, v = chosen_edge(G)
    core = [i for i in range(n) if i not in (u, v)]
    masks = [sum(1 << i for i in S) for S in nx.find_cliques(nx.complement(G))]
    X = ((np.asarray(masks, dtype=np.uint32)[:, None]
          >> np.arange(n, dtype=np.uint32)) & 1).astype(np.int8)
    k = len(masks)

    # Equivalent LP on G: assign the two endpoints disjointly on eligible core
    # atoms. Conversely project any full distribution onto the actual core.
    # Maximal FULL sets suffice because enlarging a full set never loses coverage.
    ub = np.zeros((n, k+1))
    ub[:, :k] = -X.T
    ub[[u, v], k] = 1
    rhs = np.full(n, -3/8)
    rhs[[u, v]] = 0
    eq = np.ones((1, k+1))
    eq[0, k] = 0
    cost = np.zeros(k+1)
    cost[k] = -1
    r = linprog(cost, A_ub=ub, b_ub=rhs, A_eq=eq, b_eq=[1],
                bounds=(0, None), method="highs-ds")

    if r.status == 2:
        # Even the core demands are infeasible. Find a full-graph separator.
        s = linprog(-np.ones(n), A_ub=X, b_ub=np.ones(k),
                    bounds=(0, None), method="highs-ds")
        assert s.success, s.message
        w = integer_scale(s.x)
        M = max(sum(w[i] for i in range(n) if m >> i & 1) for m in masks)
        assert 8*M < 3*sum(w)
        return None, {"edge": (u, v), "w": w, "M": M, "W": sum(w)}

    assert r.success, r.message
    idx = np.flatnonzero(r.x[:k] > 1e-10)
    mult = integer_scale(r.x[idx])
    support = [(masks[j], h) for j, h in zip(idx, mult) if h]
    T = sum(h for m, h in support)
    cov = [sum(h for m, h in support if m >> i & 1) for i in range(n)]
    assert all(8*cov[i] >= 3*T for i in core)
    assert all(not ((m >> a & 1) and (m >> b & 1))
               for m, h in support for a, b in G.edges)
    lower = F(min(cov[u], cov[v]), T)

    w = integer_scale(-r.ineqlin.marginals)
    assert w[u] + w[v] > 0
    dtype = np.int64 if sum(w) < 2**62 else object
    M = int((X @ np.asarray(w, dtype=dtype)).max())
    upper = F(8*M - 3*sum(w[i] for i in core), 8*(w[u]+w[v]))
    assert lower == upper, (lower, upper)
    if lower < F(3, 8):
        assert 8*M < 3*sum(w)

    Nu = sum(1 << a for a in G[u] if a != v)
    Nv = sum(1 << b for b in G[v] if b != u)
    A = sum(h for m, h in support if not m & Nu)
    B = sum(h for m, h in support if not m & Nv)
    U = sum(h for m, h in support if not m & Nu or not m & Nv)
    assert min(F(A, T), F(B, T), F(U, 2*T)) == lower
    return lower, {
        "edge": (u, v), "T": T, "full_masks_hex:multiplicity":
        [(format(m, "x"), h) for m, h in support],
        "P(A),P(B),P(union)": tuple(map(str, (F(A,T), F(B,T), F(U,T)))),
        "w": w, "M": M, "W": sum(w), "maximal_full_sets": k
    }

# Exhaust all two-subdivision placements on these kernels, adding the chord
# when possible. For non-polyhedral seeds also try every disjoint pair for a
# cubic completion, testing planarity and 3-connectivity after insertion.
tight = nx.from_graph6_bytes(b"Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d")
D = nx.dodecahedral_graph()
D22 = expand(D, *min(cofacial_pairs(D)), True)
def distance_score(pair):
    return (sum(min(nx.shortest_path_length(D22, a, z) for z in (20, 21))
                for e in pair for a in e), pair)
legal = sorted(cofacial_pairs(D22), key=distance_score)
seeds = []
for name, H in [("tight24", tight), ("prism12", nx.circular_ladder_graph(12)),
                ("dodeca-near", expand(D22, *legal[0], True)),
                ("dodeca-far", expand(D22, *legal[-1], True))]:
    assert set(H) == set(range(24)) and all(d == 3 for _, d in H.degree())
    assert nx.check_planarity(H)[0] and not any(nx.triangles(H).values())
    if not any(nx.is_isomorphic(H, K) for _, K in seeds):
        seeds.append((name, H))

jobs = {"cubic": [], "noncubic": []}
seen_cubic = set()
for name, H in seeds:
    poly = nx.node_connectivity(H) == 3
    legal = cofacial_pairs(H)
    edges = sorted(edge(a, b) for a, b in H.edges)
    aut = list(nx.algorithms.isomorphism.GraphMatcher(H, H).isomorphisms_iter())
    seen_pairs = set()
    for e, f in combinations_with_replacement(edges, 2):
        if (e, f) in seen_pairs:
            continue
        for p in aut:
            seen_pairs.add(tuple(sorted((edge(p[e[0]], p[e[1]]),
                                         edge(p[f[0]], p[f[1]])))))
        if poly and (e, f) not in legal:
            jobs["noncubic"].append((name, expand(H, e, f, False)))
        elif not set(e).intersection(f):
            G = expand(H, e, f, True)
            planar, emb = nx.check_planarity(G)
            if planar and nx.node_connectivity(G) == 3:
                key = cubic_key(G, emb)
                if key not in seen_cubic:
                    seen_cubic.add(key)
                    jobs["cubic"].append((name, G))
    print("kernel", name, "3-connected", poly, "automorphisms", len(aut), flush=True)

for kind, batch in jobs.items():
    print(kind, "scheduled", len(batch), flush=True)
    hist, byseed, best = Counter(), Counter(), None
    for name, G in batch:
        if monotonic() - start > 265:
            break
        assert len(G) == 26 and not any(nx.triangles(G).values())
        t, cert = exact_test(G)
        g6 = nx.to_graph6_bytes(G, nodes=list(range(26)), header=False).strip().decode()
        if t is None or t < F(3, 8):
            print("STRICT FAILURE", name, kind, g6, cert, flush=True)
            raise SystemExit
        hist[t] += 1
        byseed[name] += 1
        rank = (t, len(cert["full_masks_hex:multiplicity"]), cert["T"])
        if best is None or rank < best[0]:
            best = (rank, name, g6, cert)
    print(kind, "certified", sum(hist.values()), "by seed", dict(byseed),
          "optimum:count", {str(t): hist[t] for t in sorted(hist)}, flush=True)
    if best:
        print("minimum example", kind, str(best[0][0]), best[1:], flush=True)
print("elapsed seconds", round(monotonic()-start, 1))
```
