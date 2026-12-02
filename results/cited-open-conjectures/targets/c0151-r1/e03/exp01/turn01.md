```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement

import networkx as nx
import numpy as np
from scipy.optimize import linprog

V = range(16)
G = nx.Graph()
G.add_nodes_from(V)
for i, j in combinations(V, 2):
    r, c = divmod(i, 4)
    s, d = divmod(j, 4)
    if (r == s or c == d) ^ ((r == c) != (s == d)):
        G.add_edge(i, j)

A = nx.to_numpy_array(G, nodelist=list(V), dtype=int)
K = 8*np.eye(16, dtype=int) - 4*A + 1
assert np.array_equal(K @ K, 16*K)  # K is PSD, as are all its principal submatrices.
cliques = list(nx.find_cliques(G))
assert max(map(len, cliques)) == 3 and set(dict(G.degree()).values()) == {6}
tri = [sum(1 << i for i in c) for c in cliques if len(c) == 3]
tf = [not any((s & t) == t for t in tri) for s in range(1 << 16)]
ind = [sum(1 << i for i in c) for c in nx.find_cliques(nx.complement(G))]
assert any(all(not G.has_edge(i, j) for i, j in combinations(c, 2))
           for c in combinations(V, 4))
# Explicitly check 4-colorability once for the Ando-Lin density bound.
cover2 = {i | j for i in ind for j in ind}
assert any((a | b) == 65535 for a in cover2 for b in cover2)

autos = [tuple(1 << p[i] for i in V)
         for p in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]
seen = set()
reps = []
for s in range(1, 1 << 16):
    if s.bit_count() > 13 or s in seen:
        continue
    ids = [i for i in V if s >> i & 1]
    orb = {sum(p[i] for i in ids) for p in autos}
    assert s == min(orb)
    seen.update(orb)
    reps.append((s, ids, len(orb)))

def rational(x):
    return F(float(x)).limit_denominator(10**6)

def degree_game(B):
    k = len(B)
    res = linprog([0]*k + [-1], A_ub=np.column_stack((-B, np.ones(k))),
                  b_ub=np.zeros(k), A_eq=[[1]*k+[0]], b_eq=[1],
                  bounds=[(0, None)]*k+[(None, None)], method="highs")
    assert res.success
    w = list(map(rational, res.x[:-1]))
    y = list(map(rational, -res.ineqlin.marginals))
    assert min(w+y) >= 0 and sum(w) == sum(y) == 1
    rows = B.tolist()
    lo = min(sum(a*b for a, b in zip(row, w)) for row in rows)
    hi = max(sum(a*b for a, b in zip(row, y)) for row in rows)
    assert lo == hi  # exact primal and dual certificates; B is symmetric
    return lo

def moment_rows(B):
    # x_ii=w_i^2, x_ij=2*w_i*w_j (i<j); x>=0 and sum(x)=1.
    # Products of two nonnegative linear forms give valid linear cuts on x.
    k = len(B)
    i, j = np.triu_indices(k)
    C = np.vstack((np.eye(k, dtype=int), 9*B-4))
    cuts = [C[a,i]*C[b,j]+C[a,j]*C[b,i]
            for a, b in combinations_with_replacement(range(2*k), 2) if b >= k]
    return np.array(cuts), i, j

def exact_upper(c, cuts):
    res = linprog(-c, A_ub=-cuts, b_ub=np.zeros(len(cuts)),
                  A_eq=np.ones((1,len(c))), b_eq=[1], method="highs")
    assert res.success, res.message
    # For any lambda>=0, c.x <= (c+lambda*cuts).x <= max(c+lambda*cuts).
    # Thus the certificate is valid independently of the floating-point solver.
    u = c.tolist()
    for row, v in zip(cuts, -res.ineqlin.marginals):
        if v > 1e-10:
            f = rational(v)
            u = [a + f*b for a, b in zip(u, row.tolist())]
    return F(max(u))

counts = Counter()
labeled = Counter()
degree_values = Counter()
density_pass = []
psd_pass = []
hard = []
for s, ids, mult in reps:
    def mark(stage):
        counts[len(ids), stage] += 1
        labeled[stage] += mult

    if tf[s]:
        mark("triangle-free")
        continue
    if any(tf[s & ~i] for i in ind):
        mark("budget 1+2")
        continue
    B = A[np.ix_(ids, ids)]
    t = degree_game(B)
    degree_values[t] += 1
    if t <= F(4,9):
        mark("degree < cutoff" if t < F(4,9) else "degree = cutoff")
        continue
    cuts, i, j = moment_rows(B)
    den = exact_upper(B[i,j], cuts)
    if den <= F(16,27):
        density_pass.append((den, s))
        mark("density certified")
        continue
    # R=h*K[S,S]/(8*d) is rational PSD. Test the squared Frobenius bound.
    Ks = K[np.ix_(ids, ids)]
    best = None
    for h, d in [(1,1),(3,4),(1,2),(2,3),(5,4)]:
        obj = ((8*d*B+h*Ks)[i,j])**2
        upper = exact_upper(obj, cuts) / (8*d)**2
        best = upper if best is None else min(best, upper)
        if upper <= F(4,9):
            break
    if best <= F(4,9):
        psd_pass.append((best, s))
        mark("PSD certified")
    else:
        hard.append((hex(s), str(t), str(den), str(best)))
        mark("unresolved")

print("Vertices numbered 4*r+c, zero-based; support masks in hex.")
print("Automorphisms:", len(autos), "triangles:", len(tri), "support orbits:", len(reps))
for k in range(1,14):
    print(k, {stage: v for (n, stage), v in counts.items() if n == k})
print("Labeled support counts:", dict(labeled))
print("Exact max-min degree values after budget screen (orbit counts):",
      [(str(t), v) for t,v in sorted(degree_values.items())])
for name, data in [("density", density_pass), ("PSD", psd_pass)]:
    if data:
        val, mask = max(data)
        print(name, "largest passing upper bound:", str(val), "mask:", hex(mask))
print("Unresolved (mask, exact max-min degree, density upper, PSD upper):", hard)
```
