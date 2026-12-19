```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import floor, isqrt

import networkx as nx
import numpy as np
import sympy as sp

rng = random.Random(643)
cases = []
bounds = Counter()

# Screen whole degree sequences, independently of any sampled wiring.
for n in (20, 26, 34, 36):
    for d, D in ((4, 9), (4, 16), (9, 16)):
        row = []
        for h in (4, n // 2, n - 4):
            l = n - h
            seq = [D] * h + [d] * l
            if not nx.is_graphical(seq):
                row.append((h, "nongraphical"))
                continue
            cases.append((n, d, D, h))
            bmax = min(h * D, l * d, h * l)
            deficit = (F(1, isqrt(d)) - F(1, isqrt(D))) ** 2 / 2
            q = F(n, 2) - 1 - bmax * deficit
            assert q > 0
            S = sum(seq)
            # If lambda2 >= q, trace(A^2) and Cauchy on the remaining
            # n-2 eigenvalues require slack <= 0. Use lambda1^2 >=
            # sum(deg^2)/n and lambda1 >= S/n in separate terms.
            slack = (F(sum(x*x for x in seq), n) + q*q
                     + (F(S, n) + q)**2 / (n - 2) - S)
            if slack > 0:
                method = "trace"
            elif h == d and l == D:
                # Compare with K_{h,l}, whose lambda2 is zero.
                # Exactly hl-b edges are deleted and hl-b are inserted.
                bmin = max(0, h * (D - h + 1), l * (d - l + 1))
                slack = q*q - 4 * (h*l - bmin)
                method = "Frobenius" if slack > 0 else "unresolved"
            else:
                method = "unresolved"
            bounds[method] += 1
            row.append((h, method, str(q), str(slack)))
        print("uniform (n,d,D); entries=(h,method,q_min,slack):",
              (n, d, D), row)
print("uniform totals:", dict(bounds), flush=True)

def connected_seed(seq):
    G = nx.havel_hakimi_graph(seq)
    while not nx.is_connected(G):
        C, E = list(nx.connected_components(G))[:2]
        a, b = nx.find_cycle(G.subgraph(C))[0][:2]
        c, e = nx.find_cycle(G.subgraph(E))[0][:2]
        G.remove_edges_from([(a, b), (c, e)])
        G.add_edges_from([(a, e), (c, b)])
    return G

def switch(G, deg, fixed):
    a, c = rng.sample(range(len(G)), 2)
    if fixed and deg[a] != deg[c]:
        return None
    b = rng.choice(tuple(G[a]))
    e = rng.choice(tuple(G[c]))
    if len({a, b, c, e}) != 4 or e in G[a] or b in G[c]:
        return None
    H = G.copy()
    H.remove_edges_from([(a, b), (c, e)])
    H.add_edges_from([(a, e), (c, b)])
    return H if nx.is_connected(H) else None

def motifs(G):
    tri = next(((u, a, b) for u in G for a, b in combinations(G[u], 2)
                if b in G[a]), None)
    if tri is None:
        return None
    claw = next(((u, a, b, c) for u in G for a, b, c in combinations(G[u], 3)
                 if b not in G[a] and c not in G[a] and c not in G[b]), None)
    return (tri, claw) if claw is not None else None

def score(G):
    return float(np.linalg.eigvalsh(nx.to_numpy_array(G))[-2])

def exact_R(G):
    deg = dict(G.degree())
    counts = Counter(tuple(sorted((deg[u], deg[v]))) for u, v in G.edges())
    assert all(isqrt(x*y)**2 == x*y for x, y in counts)
    return sum(F(k, isqrt(x*y)) for (x, y), k in counts.items()), counts

def inertia(G, q):
    # Descartes sign variations are exact because the integer symmetric
    # matrix has only real roots. Trailing zero coefficients give nullity.
    a, b = q.numerator, q.denominator
    M = sp.Matrix(len(G), len(G),
                  lambda i, j: b * int(G.has_edge(i, j)) - a * int(i == j))
    coeff = list(map(int, M.charpoly().all_coeffs()))
    z = 0
    while coeff[-1] == 0:
        coeff.pop()
        z += 1
    nz = [v for v in coeff if v]
    p = sum(x*y < 0 for x, y in zip(nz, nz[1:]))
    return p, z, len(G) - p - z

def bracket(G, approx):
    k = floor(1000 * approx)
    lo, hi = F(k-1, 1000), F(k+2, 1000)
    assert inertia(G, lo)[0] >= 2
    p, z, _ = inertia(G, hi)
    assert p + z <= 1
    return str(lo), str(hi)

best = None
hist = Counter()
improved = 0
for n, d, D, h in cases:
    base = connected_seed([D]*h + [d]*(n-h))
    deg = dict(base.degree())
    retained = 0
    for restart in range(3):
        G = base.copy()
        for _ in range((restart+1) * 3 * G.number_of_edges()):
            H = switch(G, deg, False)
            if H is not None:
                G = H
        if motifs(G) is None:
            continue
        start = G
        R, counts = exact_R(start)
        b = counts[d, D]
        assert R == F(n, 2) - F(b, 2)*(F(1, isqrt(d))-F(1, isqrt(D)))**2
        v0 = v = score(G)
        for _ in range(1200):
            H = switch(G, deg, True)
            if H is not None:
                w = score(H)
                if w > v + 1e-10 and motifs(H) is not None:
                    G, v = H, w
        assert dict(G.degree()) == deg and exact_R(G) == (R, counts)
        J = inertia(G, R-1)
        hist[J] += 1
        retained += 1
        improved += int(v > v0 + 1e-10)
        gap = float(R-1) - v
        if best is None or gap < best[0]:
            best = (gap, (n,d,D,h), start, G, R, b, J, v0, v)
        if J[0] >= 2:
            print("COUNTEREXAMPLE:", (n,d,D,h), "b,R,inertia(+0-):", b,R,J,
                  "triangle,claw:", motifs(G), "edges:", sorted(G.edges()), flush=True)
    if retained == 0:
        print("no eligible seed sampled:", (n,d,D,h))

print("retained:", sum(hist.values()), "numerically improved:", improved,
      "exact inertia histogram (+,0,-):", dict(sorted(hist.items())))
if best is not None:
    _, case, start, G, R, b, J, v0, v = best
    print("closest sampled:", case, "b,R,inertia:", b,R,J,
          "triangle,claw(center first):", motifs(G))
    print("certified open lambda2 intervals, before and after fixed-b switches:",
          bracket(start, v0), bracket(G, v))
    for label, H in (("before", start), ("after", G)):
        print(label, "graph6:", nx.to_graph6_bytes(H, header=False).decode().strip())
```
