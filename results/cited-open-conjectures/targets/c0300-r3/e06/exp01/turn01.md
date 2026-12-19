```python
from collections import Counter
from fractions import Fraction
from functools import cache
from importlib.util import find_spec
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path
from shutil import which

import networkx as nx
import numpy as np
from scipy.optimize import linprog

print("generators:", {s: which(s) for s in (
    "plantri", "minibaum", "genreg", "geng", "nauty-geng", "nauty-planarg",
    "nauty-shortg", "nauty-multig", "cc") if which(s)})
print("modules:", [s for s in ("pynauty", "igraph", "sage", "numba") if find_spec(s)])
print("local census files:", sorted({str(p) for pat in
      ("*.g6", "*.g6.gz", "*.s6", "*.planarcode", "*plantri*")
      for p in Path(".").glob(pat)})[:80])

# Start with a kernel known to have at least one tight subdivision, so the
# first run exercises the hull test as well as the graph-generation filter.
seed = nx.Graph()
for t in (0, 8, 16):
    seed.add_edges_from((t+i, t+(i+1)%8) for i in range(8))
    seed.add_edges_from([(t, t+4), (t+3, t+7)])
seed.add_edges_from([(5, 9), (6, 10), (13, 17), (14, 18)])
assert nx.check_planarity(seed)[0]
H = seed.copy()
for v in sorted(v for v, d in seed.degree() if d == 2):
    x, y = H[v]
    assert x != y and not H.has_edge(x, y)
    H.remove_node(v)
    H.add_edge(x, y)
H = nx.convert_node_labels_to_integers(H, ordering="sorted")
assert len(H) == 20 and all(d == 3 for _, d in H.degree())
E = sorted(tuple(sorted(e)) for e in H.edges())
index = {e:i for i,e in enumerate(E)}
perms = [tuple(index[tuple(sorted((f[u], f[v])))] for u,v in E)
         for f in nx.isomorphism.GraphMatcher(H, H).isomorphisms_iter()]
triangles = [frozenset(index[e] for e in ((u,v), (u,z), (v,z)))
             for u,v in E for z in H[u] if z > v and z in H[v]]
print("kernel edges:", E, "automorphisms:", len(perms), flush=True)

def independent_sets_test(G):
    N = [sum(1 << u for u in G[v]) for v in range(24)]
    full = (1 << 24) - 1

    @cache
    def alpha(P):
        if not P:
            return 0
        b = P & -P
        Q = P ^ b
        return max(alpha(Q), 1 + alpha(Q & ~N[b.bit_length()-1]))

    a = alpha(full)
    if a != 9:
        alpha.cache_clear()
        return a, None

    sets = []
    def collect(P, k, used):
        if k == 0:
            sets.append(used)
        elif alpha(P) >= k:
            b = P & -P
            Q = P ^ b
            collect(Q, k, used)
            collect(Q & ~N[b.bit_length()-1], k-1, used | b)
    collect(full, 9, 0)
    alpha.cache_clear()
    A = np.array([[(s >> v) & 1 for s in sets] for v in range(24)], dtype=int)
    r = linprog(np.zeros(len(sets)), A_eq=A, b_eq=np.full(24, 3/8),
                bounds=(0, None), method="highs-ds")
    if r.success:
        J = np.flatnonzero(r.x > 1e-10)
        nums = [Fraction(float(r.x[j])).limit_denominator(10**7) for j in J]
        def verified():
            return (min(nums) >= 0 and sum(nums) == 1 and
                    all(sum(p for j,p in zip(J, nums) if A[v,j]) == Fraction(3,8)
                        for v in range(24)))
        if not verified():
            import sympy as sp
            sol, params = sp.Matrix(A[:,J]).gauss_jordan_solve(sp.ones(24,1)*sp.Rational(3,8))
            assert params.rows == 0
            nums = [Fraction(int(x.p), int(x.q)) for x in sol]
        assert verified()
        D = lcm(*(p.denominator for p in nums))
        return 9, (len(sets), D, [(sets[j], int(D*p)) for j,p in zip(J, nums)])

    assert r.status == 2, r.message
    dual = linprog([-3]*24+[8], A_ub=np.column_stack([A.T, -np.ones(len(sets))]),
                   b_ub=np.zeros(len(sets)), bounds=[(-1,1)]*24+[(None,None)],
                   method="highs-ds")
    assert dual.success
    q = [Fraction(float(x)).limit_denominator(10**7) for x in dual.x[:24]]
    D = lcm(*(x.denominator for x in q))
    sep = [int(D*x) for x in q]
    assert 8*max(sum(x for v,x in enumerate(sep) if s >> v & 1)
                 for s in sets) < 3*sum(sep)
    w = [x+1+sum(map(abs,sep)) for x in sep]
    @cache
    def mw(P):
        if not P:
            return 0
        b = P & -P
        v = b.bit_length()-1
        return max(mw(P^b), w[v]+mw((P^b) & ~N[v]))
    aw = mw(full)
    assert 8*aw < 3*sum(w)
    print("COUNTEREXAMPLE:", sorted(G.edges()), "w:", w,
          "alpha_w:", aw, "8alpha_w:", 8*aw, "3w(V):", 3*sum(w), flush=True)
    raise SystemExit

seen = set()
hist = Counter()
raw = Counter()
nine_counts = Counter()
example = None
for placement in combinations_with_replacement(range(len(E)), 4):
    if placement in seen:
        continue
    orbit = {tuple(sorted(p[i] for i in placement)) for p in perms}
    seen.update(orbit)
    if any(t.isdisjoint(placement) for t in triangles):
        continue
    mult = Counter(placement)
    G = nx.Graph()
    nxt = 20
    for i,(u,v) in enumerate(E):
        path = [u, *range(nxt, nxt+mult[i]), v]
        nx.add_path(G, path)
        nxt += mult[i]
    assert nxt == 24 and not any(nx.triangles(G).values())
    a, cert = independent_sets_test(G)
    hist[a] += 1
    raw[a] += len(orbit)
    if cert is not None:
        nine_counts[cert[0]] += 1
        if example is None:
            example = (placement, cert)
assert len(seen) == 40920 and hist[9] > 0
print("triangle-free subdivisions by alpha, up to isomorphism:", sorted(hist.items()))
print("triangle-free subdivisions by alpha, before quotient:", sorted(raw.items()))
print("number of nine-sets -> number of exactly balanced tight hosts:", sorted(nine_counts.items()))
print("example (placement indices, (nine-set count, denominator, (vertex bitmask,numerator) list)):",
      example)
```
