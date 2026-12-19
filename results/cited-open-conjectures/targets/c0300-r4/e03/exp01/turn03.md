```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import lcm
import base64, json, zlib
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

H = nx.cycle_graph(8)
H.add_edges_from([(0, 4), (1, 5)])
T = tuple(v for v in H if H.degree(v) == 2)
core_sets = [set(s) for s in nx.find_cliques(nx.complement(H)) if len(s) == 3]
print("core triples using only the indicated terminal:",
      {v: sorted(next(s for s in core_sets if s.intersection(T) == {v})) for v in T})
for U in combinations(T, 3):
    K = H.copy()
    K.add_edges_from((8, v) for v in U)
    assert not nx.check_planarity(K)[0]
print("no connected external component can attach to three terminals")

# This enumeration covers every tight 24-vertex graph containing H.
# Write R=G-H. Two nonadjacent saturated core vertices extend any set of R,
# so 6 <= alpha(R) <= 7. If alpha(R)=7, every maximum set of R must block
# all four terminals (use the triples above). A connected R cannot do this
# by planarity. Otherwise every component C has a forced vertex x adjacent
# to a terminal. HT06 on C-x gives alpha(C) >= 3|C|/8+5/8; summing over at
# least two components contradicts alpha(R)=7. Thus R is tight componentwise.
# If R is disconnected it consists of two 8-cores. Two of the three cores
# have an edge between them and form a connected tight 16-vertex block.
catalog16 = [
    "Ohc__OE@OE?C?D?A_?_?B",
    "Ohc__OE@OE?C?D?B??O?B",
    "Ohcg_K@?G@?A?B?B??O?B",
    "Ohcg_KA?W@?A?B?B??O?B",
    "Ohd@?_K@?E?Q?W?C_@G?H",
    "OheA@COA?K?a?W?K?@O?J",
]
buckets = defaultdict(list)
reps = []
counts = Counter()
for i, code in enumerate(catalog16):
    R = nx.from_graph6_bytes(code.encode())
    B = nx.disjoint_union(H, R)
    P = [v for v in R if R.degree(v) == 2]
    for t in range(1, min(len(T), len(P)) + 1):
        for U in combinations(T, t):
            for V in permutations(P, t):
                cross = tuple(zip(U, (v + 8 for v in V)))
                G = B.copy()
                G.add_edges_from(cross)
                planar, emb = nx.check_planarity(G)
                counts[t, planar] += 1
                if not planar:
                    continue
                emb.check_structure()
                key = (G.number_of_edges(), nx.weisfeiler_lehman_graph_hash(G, iterations=5))
                if any(nx.is_isomorphic(G, Q) for Q in buckets[key]):
                    continue
                buckets[key].append(G)
                reps.append((i, cross, G))
print("labeled joins by (cut size,planar)", sorted(counts.items()))
print("nonisomorphic graphs", len(reps), flush=True)

def certificate(G):
    n = len(G)
    assert nx.is_connected(G) and max(dict(G.degree()).values()) <= 3
    assert not any(nx.triangles(G).values())
    cl = list(nx.find_cliques(nx.complement(G)))
    k = max(map(len, cl))
    assert 8*k == 3*n
    M = sorted(sum(1 << v for v in s) for s in cl if len(s) == k)
    A = np.array([[1]*len(M)] + [[(s >> v) & 1 for s in M] for v in range(n)])
    b = [8] + [3]*n
    res = linprog(np.zeros(len(M)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
    if res.success:
        J = np.flatnonzero(res.x > 1e-10)
        C = sp.Matrix(A[:, J].tolist())
        x, free = C.gauss_jordan_solve(sp.Matrix(b))
        assert not free.rows and C*x == sp.Matrix(b) and all(t >= 0 for t in x)
        D = lcm(*(int((t/8).q) for t in x))
        atoms = [(M[int(j)], int(D*t/8)) for j, t in zip(J, x) if t]
        assert sum(p for s,p in atoms) == D
        assert all(8*sum(p for s,p in atoms if s >> v & 1) == 3*D for v in G)
        return len(M), D, atoms
    assert res.status == 2, res.message
    sep = linprog([-3]*n+[8], A_ub=np.c_[A[1:].T, -np.ones(len(M))],
                  b_ub=np.zeros(len(M)), bounds=[(0,1)]*n+[(None,None)], method="highs-ds")
    assert sep.success
    for bits in range(3,54):
        r = [Fraction(float(t)).limit_denominator(1 << bits) for t in sep.x[:n]]
        d = lcm(*(t.denominator for t in r))
        a = [int(d*t) for t in r]
        a = [t-min(a) for t in a]
        if 8*max(sum(a[v] for v in G if s >> v & 1) for s in M) < 3*sum(a):
            break
    else:
        raise ArithmeticError("no verified separator")
    w = [t+1+sum(a) for t in a]
    closed = [(1 << v) | sum(1 << u for u in G[v]) for v in range(n)]
    @cache
    def mwis(s):
        if not s:
            return 0
        bit = s & -s
        v = bit.bit_length()-1
        return max(mwis(s ^ bit), w[v]+mwis(s & ~closed[v]))
    W = mwis((1 << n)-1)
    assert 8*W < 3*sum(w)
    print("COUNTEREXAMPLE edges", sorted(G.edges()), "alpha", k, "a", a, "w", w,
          "W", W, "8W", 8*W, "3sum", 3*sum(w), flush=True)
    raise SystemExit

records = []
for i, cross, G in reps:
    m, D, atoms = certificate(G)
    records.append([i, cross, m, D, atoms])
    print("seed", i, "cross", cross, "edges", G.number_of_edges(),
          "max_sets", m, "den", D, "support", len(atoms), flush=True)
print("feasible classes by edge count", sorted(Counter(G.number_of_edges() for _,_,G in reps).items()))
print("exact records: base85(zlib(JSON([seed,cross,max_set_count,D,[[mask,numerator],...]])))",
      base64.b85encode(zlib.compress(json.dumps(records,separators=(",",":")).encode(),9)).decode())
```
