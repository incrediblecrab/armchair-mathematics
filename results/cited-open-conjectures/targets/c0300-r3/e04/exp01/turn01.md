```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def edge(u, v):
    return (min(u, v), max(u, v))

def insert(buckets, G):
    # Multiplicity is an edge attribute; loops are retained.
    key = tuple(sorted(
        (tuple(sorted(Counter(nx.single_source_shortest_path_length(G, v).values()).items())),
         tuple(sorted(d["m"] for _, _, d in G.edges(v, data=True))),
         G.has_edge(v, v))
        for v in G))
    bucket = buckets[key]
    if any(nx.is_isomorphic(G, K, edge_match=lambda a, b: a["m"] == b["m"])
           for K in bucket):
        return False
    bucket.append(G)
    return True

def multigraph(E):
    G = nx.Graph()
    for (u, v), m in Counter(E).items():
        G.add_edge(u, v, m=m)
    return G

def copies(G):
    return sorted(edge(u, v) for u, v, d in G.edges(data=True) for _ in range(d["m"]))

def next_parents(parents, n, final=False):
    buckets = defaultdict(list)
    for G in parents:
        E = copies(G)
        seen = set()
        def add(F, require_simple=False):
            F = tuple(sorted(edge(a, b) for a, b in F))
            if F in seen:
                return
            seen.add(F)
            loops = any(a == b for a, b in F)
            extra = len(F) - len(set(F))
            if (require_simple and (loops or extra)) or (final and (loops or extra > 1)):
                return
            K = multigraph(F)
            if nx.check_planarity(K)[0]:
                insert(buckets, K)
        for i, (a, b) in enumerate(E):
            R = E[:i] + E[i+1:]
            # Inverses of removing a pendant loop or smoothing a doubled edge.
            if not final:
                add(R + [(a,n), (b,n), (n,n+1), (n+1,n+1)])
            add(R + [(a,n), (n,n+1), (n,n+1), (n+1,b)])
        if any(a == b for a, b in E) or len(E) - len(set(E)) > 2:
            continue
        for i, j in combinations(range(len(E)), 2):
            a, b = E[i]
            c, d = E[j]
            R = [e for k, e in enumerate(E) if k != i and k != j]
            # Every connected simple cubic graph has a nonbridge edge.
            # Deleting it and smoothing its two endpoints gives this inverse.
            add(R + [(a,n), (b,n), (c,n+1), (d,n+1), (n,n+1)], True)
    return [G for bucket in buckets.values() for G in bucket]

def pieces(parent, n):
    E = copies(parent)
    if any(a == b for a, b in E) or len(E) - len(set(E)) > 1:
        return
    seen = set()
    for i, j in combinations(range(len(E)), 2):
        a, b = E[i]
        c, d = E[j]
        R = E[:i] + E[i+1:j] + E[j+1:]
        if len(set(R)) != len(R) or (a,b) in R or (c,d) in R:
            continue
        F = tuple(sorted(R + [(a,n), (b,n), (c,n+1), (d,n+1)]))
        if F in seen:
            continue
        seen.add(F)
        H = multigraph(F)
        if any(nx.triangles(H).values()):
            continue
        # Checks cofaciality in some embedding, not just one fixed embedding.
        H.add_edge(n, n+1)
        planar = nx.check_planarity(H)[0]
        H.remove_edge(n, n+1)
        if planar:
            yield H

def independent_matrix(G):
    N = len(G)
    sets = [0]
    for v in range(N):
        nb = sum(1 << u for u in G[v])
        sets += [s | (1 << v) for s in sets if not (s & nb)]
    masks = np.array(sets, dtype=np.int64)
    A = ((masks[None,:] >> np.arange(N)[:,None]) & 1).astype(np.int64)
    return sets, A

def integralize(values):
    f = [Q(float(v)).limit_denominator(10**7) for v in values]
    d = lcm(*(x.denominator for x in f))
    return d, [int(x*d) for x in f]

def endpoints(H):
    n = len(H)
    masks, A = independent_matrix(H)
    B = np.vstack([np.ones(len(masks), dtype=np.int64), A])
    both = A[-2] * A[-1]
    result = []
    for sign in (1, -1):
        r = linprog(sign*both, A_eq=B, b_eq=[1]+[3/8]*n, method="highs-ds")
        if r.status == 2:
            return None
        assert r.success, r.message
        supp = np.flatnonzero(r.x > 0)
        D, p = integralize(r.x[supp])
        E, y = integralize(r.eqlin.marginals)
        # Object arithmetic prevents integer overflow in the exact checks.
        mass = B[:,supp].astype(object) @ p
        assert min(p) >= 0 and mass[0] == D and all(8*k == 3*D for k in mass[1:])
        assert all(z <= c for z,c in zip(np.array(y, dtype=object) @ B, E*both.astype(object)*sign))
        t = Q(sum(k*int(both[j]) for j,k in zip(supp,p)), D)
        assert sign*t == Q(8*y[0] + 3*sum(y[1:]), 8*E)
        result.append((t, (D, [(masks[j],k) for j,k in zip(supp,p) if k]), (E,y)))
    return result

def obstruction(H, length):
    K = H.copy()
    n = len(H)
    if length:
        nx.add_path(K, [n-2] + list(range(n,n+length-1)) + [n-1])
    assert nx.check_planarity(K)[0] and max(dict(K.degree()).values()) <= 3
    assert not any(nx.triangles(K).values())
    masks, A = independent_matrix(K)
    r = linprog(-np.ones(len(K)), A_ub=A.T, b_ub=np.ones(len(masks)), method="highs-ds")
    assert r.success, r.message
    _, w = integralize(r.x)
    scores = np.array(w, dtype=object) @ A
    alpha = max(scores)
    assert min(w) >= 0 and 8*alpha < 3*sum(w)
    print("STRICT HIT", "path length", length, "edges", sorted(edge(*e) for e in K.edges),
          "weights", w, "alpha_w", alpha, "maximizer mask", masks[np.argmax(scores)],
          "gap", 3*sum(w)-8*alpha, flush=True)
    raise SystemExit

parents = [multigraph([(0,1)]*3), multigraph([(0,0),(0,1),(1,1)])]
best = {}
for n in range(2, 13, 2):
    if n > 2:
        parents = next_parents(parents, n-2, final=(n == 12))
    hist = Counter()
    for parent in parents:
        # The two degree-two vertices identify the unordered marked pair;
        # smoothing them uniquely identifies the parent up to isomorphism.
        marked = defaultdict(list)
        for H in pieces(parent, n):
            if not insert(marked, H):
                continue
            sol = endpoints(H)
            if sol is None:
                obstruction(H, 0)
            L,U = sol[0][0],sol[1][0]
            hist[L,U] += 1
            if U < Q(1,8) or L > Q(1,4):
                obstruction(H, 2 if U < Q(1,8) else 3)
            for key, rank in (("smallest U", (U,-L)), ("largest L", (-L,U)),
                              ("narrowest", (U-L,U))):
                if key not in best or rank < best[key][0]:
                    best[key] = (rank, sorted(edge(*e) for e in H.edges), sol)
    print("H order", n+2, "marked classes", sum(hist.values()),
          "exact (L,U):count", sorted((str(l),str(u),k) for (l,u),k in hist.items()), flush=True)
for key, (_, edges, sol) in best.items():
    print(key, "edges", edges, "terminals = two largest labels",
          "(endpoint, (denominator, mask-mass pairs), (dual denominator, coefficients))",
          [(str(t),p,y) for t,p,y in sol], flush=True)
```
