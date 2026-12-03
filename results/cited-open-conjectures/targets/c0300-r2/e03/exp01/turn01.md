```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from shutil import which
from importlib.util import find_spec

import networkx as nx
import numpy as np
from scipy.optimize import linprog

print("Generators:", {s: which(s) for s in (
    "plantri", "geng", "nauty-geng", "genreg", "minibaum", "planarg",
    "nauty-planarg", "labelg", "nauty-labelg", "cc")}, flush=True)
print("Modules:", {s: bool(find_spec(s)) for s in (
    "pynauty", "igraph", "planarity", "pysat", "highspy")}, flush=True)

patches = [
    b"OBOGcSC_HG?R_??Gg?@?@",
    b"OIOGcSC_HG?R_??Gc??_@",
    b"O]?GOKG?[@GBG?C?__?C@",
    b"OAOg_S?_cA?dK??KoCB??",
    b"OIO__SC_cAOCK??K`_??X",
]

def independent_masks(G):
    assert set(G) == set(range(len(G)))
    masks = [0]
    for v in range(len(G)):
        neighbors = sum(1 << j for j in G[v])
        masks += [m | (1 << v) for m in masks if not (m & neighbors)]
    return np.array(masks, dtype=np.int64)

def incidence(n, masks):
    return np.vstack([np.ones(len(masks), dtype=int)] +
                     [(masks >> j) & 1 for j in range(n)])

def integers(vec, limit):
    q = [F(float(t)).limit_denominator(limit) for t in vec]
    d = lcm(*(t.denominator for t in q))
    return np.array([int(t*d) for t in q], dtype=object), d

def witness(G):
    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) <= 3
    assert not any(nx.triangles(G).values())
    masks = independent_masks(G)
    A = incidence(len(G), masks)[1:].T
    lp = linprog(-np.ones(len(G)), A_ub=A, b_ub=np.ones(len(masks)),
                 bounds=(0, None), method="highs")
    assert lp.success, lp.message
    for limit in (32, 1024, 1000000):
        w, _ = integers(lp.x, limit)
        k = gcd(*map(int, w))
        if not k:
            continue
        w //= k
        weights = A @ w
        alpha = int(max(weights))
        if min(w) >= 0 and 8*alpha < 3*sum(w):
            print("COUNTEREXAMPLE edges=", sorted(G.edges()), "w=", w.tolist(),
                  "number_of_independent_sets=", len(masks), "alpha_w=", alpha,
                  "maximizer_mask=", hex(int(masks[np.argmax(weights)])),
                  "8alpha_w=", 8*alpha, "3w(V)=", 3*sum(w), flush=True)
            raise SystemExit
    raise ArithmeticError("No exact separating weight verified")

def interval(G, masks, u, v):
    A = incidence(len(G), masks)
    b = np.array([8] + [3]*len(G))
    ports = (1 << u) | (1 << v)
    both = ((masks & ports) == ports).astype(int)
    endpoints, proofs = [], []
    for sign in (1, -1):
        c = sign*both
        lp = linprog(c, A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
        if lp.status == 2:
            witness(G)
        assert lp.success, lp.message
        J = np.flatnonzero(lp.x > 0)
        for limit in (128, 4096, 1000000, 10000000):
            p, D = integers(lp.x[J], limit)
            y, E = integers(lp.eqlin.marginals, limit)
            # p/D is ticket mass (total 8); y/E is a dual lower bound.
            if min(p) < 0 or not np.array_equal(A[:, J] @ p, b.astype(object)*D):
                continue
            if np.any(A.T @ y > c.astype(object)*E):
                continue
            primal = F(int(c[J] @ p), D)
            if primal == F(int(b @ y), E):
                endpoints.append(sign*primal/8)
                proofs.append((8*D, [(hex(int(masks[j])), int(t))
                                      for j, t in zip(J, p) if t],
                               E, y.tolist()))
                break
        else:
            raise ArithmeticError(("Uncertified endpoint", u, v, sign))
    lo, hi = endpoints
    if hi < F(1, 8) or lo > F(1, 4):
        H = G.copy()
        interior = [len(G)] if hi < F(1, 8) else [len(G), len(G)+1]
        nx.add_path(H, [u, *interior, v])
        witness(H)
    return lo, hi, proofs

rows = []
for k, data in enumerate(patches, 1):
    G = nx.from_graph6_bytes(data)
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    masks = independent_masks(G)
    sizes = [int(m).bit_count() for m in masks]
    alpha = max(sizes)
    assert 8*alpha == 3*len(G)
    maximum = masks[np.array(sizes) == alpha]
    ports = [v for v in G if G.degree(v) == 2]
    print("Patch", k, "alpha", alpha, "maximum sets", len(maximum),
          "degree-two vertices", ports, flush=True)
    for u, v in combinations(ports, 2):
        if G.has_edge(u, v):
            continue
        H = G.copy()
        H.add_edge(u, v)
        if not nx.check_planarity(H)[0]:
            continue
        lo, hi, proofs = interval(G, maximum, u, v)
        print("  pair", (u, v), "exact interval", str(lo), str(hi), flush=True)
        rows.append((k, u, v, lo, hi, proofs))

if rows:
    for label, i, row in [
        ("smallest upper endpoint", 1, min(rows, key=lambda a: a[4])),
        ("largest lower endpoint", 0, max(rows, key=lambda a: a[3])),
    ]:
        print(label, row[:5], "certificate (probability denominator, "
              "mask/numerator pairs, dual denominator, signed-min dual numerators):",
              row[5][i], flush=True)

# First cubic-core subfamily through order 22. Rotations and exchange of
# the two rings cover all prism edges from the two representatives.
for k in range(4, 12):
    core = nx.circular_ladder_graph(k)
    for u, v in ((0, 1), (0, k)):
        G = core.copy()
        G.remove_edge(u, v)
        masks = independent_masks(G)
        lo, hi, _ = interval(G, masks, u, v)
        print("Prism", 2*k, "deleted", (u, v), "all sets", len(masks),
              "exact interval", str(lo), str(hi), flush=True)
```
