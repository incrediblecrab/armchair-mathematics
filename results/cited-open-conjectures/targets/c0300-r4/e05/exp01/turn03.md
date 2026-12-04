```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog

codes = [
    "Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G?GC??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?GA?C??H??@G???_?@@",
    "WhcGGc@?GCc@@@O?_?K?@?????G@?G??C??H??@G???_?@@",
    "WhcGGc@?GCc@@@O?_?K?@?????G@?G?_C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????I??G??C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????H??G??C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????I??H??C??H??@G???_?@@",
]

def integerize(values):
    q = [Q(float(x)).limit_denominator(10**7) for x in values]
    d = math.lcm(*(x.denominator for x in q))
    return d, [int(x*d) for x in q]

def matrix(values):
    return np.array(values, dtype=np.int64 if sum(map(abs, values)) < 2**60 else object)

def separator(G):
    sets = list(nx.find_cliques(nx.complement(G)))
    V = np.zeros((len(sets), len(G)), dtype=np.int64)
    for i, I in enumerate(sets):
        V[i, I] = 1
    r = linprog(-np.ones(len(G)), A_ub=V, b_ub=np.ones(len(V)), method="highs-ds")
    assert r.success
    _, w = integerize(r.x)
    g = math.gcd(*w)
    w = [v//g for v in w]
    M = max(sum(w[v] for v in I) for I in sets)
    W = sum(w)
    assert min(w) >= 0 and 8*M < 3*W
    print("HIT", sorted(tuple(sorted(e)) for e in G.edges()), "w", w,
          "M", M, "W", W, "maximal sets", len(sets), flush=True)

def experiment(idx, code):
    H = nx.from_graph6_bytes(code.encode())
    ports = [u for u in H if H.degree(u) == 2]
    allsets = list(nx.find_cliques(nx.complement(H)))
    assert max(map(len, allsets)) == 9
    masks = sorted(sum(1 << v for v in I) for I in allsets if len(I) == 9)
    A = np.array([[1]*len(masks)] + [[(m >> v) & 1 for m in masks] for v in range(24)],
                 dtype=np.int64)
    if not ports:
        print("CORE", idx, "no ports;", len(masks), "maximum sets", flush=True)
        return
    neighborhoods = {}
    for k in (2, 3):
        for S in it.combinations(ports, k):
            if any(H.has_edge(u, v) for u, v in it.combinations(S, 2)):
                continue
            J = H.copy()
            J.add_edges_from((24, u) for u in S)
            if nx.check_planarity(J)[0]:
                neighborhoods[sum(1 << u for u in S)] = S
    N = sorted(neighborhoods)
    miss = {s: np.array([int(not (m & s)) for m in masks], dtype=np.int64) for s in N}
    aut = {tuple(f[u] for u in ports)
           for f in nx.algorithms.isomorphism.GraphMatcher(H, H).isomorphisms_iter()}
    actions = [{s: sum(1 << images[i] for i, u in enumerate(ports) if (s >> u) & 1)
                for s in N} for images in sorted(aut)]
    eq = np.column_stack((A, np.zeros(25)))
    rhs = [1] + [3/8]*24
    c = [0]*len(masks) + [-1]
    hist = Counter()
    reps = 0
    worst = None
    witness = None
    def families(prefix, avail, k):
        if not k:
            yield prefix
        else:
            for i, s in enumerate(avail):
                yield from families(prefix+(s,), [r for r in avail[i+1:] if not (r & s)], k-1)
    for k in range(1, len(ports)//2+1):
        for F in families((), N, k):
            orbit = {tuple(sorted(f[s] for s in F)) for f in actions}
            if F != min(orbit):
                continue
            G = H.copy()
            for j, s in enumerate(F):
                G.add_edges_from((24+j, v) for v in neighborhoods[s])
            if k > 1 and not nx.check_planarity(G)[0]:
                continue
            B = np.array([miss[s] for s in F])
            r = linprog(c, A_ub=np.column_stack((-B, np.ones(k))), b_ub=np.zeros(k),
                        A_eq=eq, b_eq=rhs, method="highs-ds")
            assert r.success, r.message
            support = np.flatnonzero(r.x[:-1] > 0)
            T, pp = integerize(r.x[support])
            p = matrix(pp)
            assert min(pp) >= 0 and sum(pp) == T
            assert np.all(A[1:, support] @ p == 3*T//8) and T % 8 == 0
            t = Q(int(min(B[:, support] @ p)), T)
            d, dual = integerize(-np.r_[r.eqlin.marginals, r.ineqlin.marginals])
            a, b = dual[:25], dual[25:]
            assert min(b) >= 0 and sum(b) == d
            assert np.all(matrix(a) @ A >= matrix(b) @ B)
            assert Q(8*a[0]+3*sum(a[1:]), 8*d) == t
            reps += 1
            hist[k, str(t)] += len(orbit)
            if worst is None or t < worst:
                worst = t
                witness = ([neighborhoods[s] for s in F], T,
                           [(format(masks[i],"x"), v) for i, v in zip(support,pp)])
            if t < Q(3,8):
                separator(G)
                return
    print("CORE", idx, "ports", len(ports), "maxsets", len(masks), "orbit LPs", reps,
          "labeled histogram (attachments,optimum)", sorted(hist.items()), flush=True)
    if worst is not None:
        print("MIN", idx, str(worst), witness, flush=True)

for i, s in enumerate(codes, 1):
    experiment(i, s)
```
