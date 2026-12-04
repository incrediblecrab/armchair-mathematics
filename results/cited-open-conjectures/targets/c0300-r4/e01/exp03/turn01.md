```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

n = 14
V = range(n)
target = Fraction(8, 3)

def edge(a, b):
    return (min(a, b), max(a, b))

# a_i = i, b_i = 7+i.
seed = frozenset(e for i in range(7) for e in (
    edge(i, (i+1) % 7), edge(7+i, 7+(i+2) % 7), (i, 7+i)
))

def switches(E):
    for e, f in combinations(sorted(E), 2):
        a, b = e
        c, d = f
        if a in f or b in f:
            continue
        for g, h in ((edge(a,c), edge(b,d)), (edge(a,d), edge(b,c))):
            if g not in E and h not in E:
                yield (E - {e,f}) | {g,h}, (e,f,g,h)

seen_labels = set()
buckets = defaultdict(list)

def new_class(E):
    if E in seen_labels:
        return None
    seen_labels.add(E)
    A = np.zeros((n,n), dtype=np.int64)
    for i, j in E:
        A[i,j] = A[j,i] = 1
    assert np.all(A.sum(axis=1) == 3)
    P = A @ A
    diagonals = []
    for k in range(3, 10):
        P = P @ A
        diagonals.append(P.diagonal().tolist())
    # Closed-walk counts only bucket candidates; merging requires an isomorphism.
    tags = list(zip(*diagonals))
    bucket = buckets[tuple(sorted(tags))]
    G = nx.Graph()
    G.add_nodes_from((v, {"tag": tags[v]}) for v in V)
    G.add_edges_from(sorted(E))
    if any(nx.is_isomorphic(G, H, node_match=lambda x,y: x["tag"] == y["tag"])
           for H in bucket):
        return None
    bucket.append(G)
    return G

def integers(xs):
    fs = [Fraction(float(x)).limit_denominator(100000) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    return [int(x*d) for x in fs], d

def certify(E):
    adj = [0]*n
    for v, t in E:
        adj[v] |= 1 << t
        adj[t] |= 1 << v
    ok = bytearray(1 << n)
    ok[0] = 1
    for s in range(1, 1 << n):
        b = s & -s
        t = s ^ b
        ok[s] = ok[t] and not (adj[b.bit_length()-1] & t)
    independent = [s for s in range(1 << n) if ok[s]]
    maximal = [s for s in independent
               if not any(ok[s | (1 << v)] for v in V if not (s >> v & 1))]
    rows = [[s >> v & 1 for v in V] for s in maximal]
    lp = linprog(-np.ones(n), A_ub=rows, b_ub=np.ones(len(rows)),
                 bounds=(0, None), method="highs-ds")
    assert lp.success, lp.message
    w, D = integers(lp.x)
    y, C = integers(-lp.ineqlin.marginals)
    assert min(w) >= 0 and min(y) >= 0
    independent_weight = max(sum(w[v] for v in V if s >> v & 1)
                             for s in independent)
    coverage = [sum(k for k, s in zip(y, maximal) if s >> v & 1) for v in V]
    q = Fraction(sum(w), D)
    assert independent_weight <= D and min(coverage) >= C
    assert q == Fraction(sum(y), C)  # matching feasible rational LP certificates
    assert (q > target) == (3*sum(w) > 8*independent_weight)
    alpha = max(s.bit_count() for s in independent)
    return q, alpha, {
        "subsets_checked": len(ok), "independent_sets": len(independent),
        "maximal_sets": len(maximal), "alpha": alpha,
        "alpha_witness": [v for v in V if max(independent, key=int.bit_count) >> v & 1],
        "integer_vertex_weights": w, "total_weight": sum(w),
        "max_independent_weight": independent_weight,
        "coloring_(hex_mask,multiplicity)": [(hex(s), k) for s,k in zip(maximal,y) if k],
        "total_multiplicity": sum(y), "min_vertex_coverage": min(coverage)
    }

G0 = new_class(seed)
assert not any(nx.triangles(G0).values()) and not nx.check_planarity(G0)[0]
q0, a0, cert0 = certify(seed)
print("Nonplanar seed:", "chi_f", str(q0), cert0, flush=True)

frontier = [(seed, ())]
results = []
for depth in (1, 2):
    nxt = []
    triangle_free = planar_tf = 0
    hist = Counter()
    for E, path in frontier:
        for F, move in switches(E):
            H = new_class(F)
            if H is None:
                continue
            trace = path + (move,)
            nxt.append((F, trace))  # Keep triangular and nonplanar intermediates.
            if any(nx.triangles(H).values()):
                continue
            triangle_free += 1
            planar, embedding = nx.check_planarity(H)
            if not planar:
                continue
            embedding.check_structure()
            planar_tf += 1
            q, alpha, cert = certify(F)
            hist[alpha, q] += 1
            results.append((q, trace, cert))
    print("Minimum switch depth", depth, "new isomorphism classes", len(nxt),
          "triangle-free", triangle_free, "planar triangle-free", planar_tf,
          "histogram (alpha, chi_f, count)",
          [(a, str(q), k) for (a,q), k in sorted(hist.items())], flush=True)
    frontier = nxt

if results:
    q, path, cert = max(results, key=lambda r: r[0])
    print("Largest planar triangle-free chi_f:", str(q),
          "strict obstructions:", sum(x[0] > target for x in results))
    print("Switches (remove first two edges, add last two):", path)
    print("Exact extremizer certificate:", cert)
else:
    print("No planar triangle-free graph within two switches.")
```
