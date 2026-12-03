```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
from shutil import which
from time import monotonic
import base64, json, subprocess, zlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def adjacency(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def edges(a):
    return [(u, v) for u, m in enumerate(a)
            for v in range(u + 1, len(a)) if m >> v & 1]

def graph(a):
    G = nx.Graph()
    G.add_nodes_from(range(len(a)))
    G.add_edges_from(edges(a))
    return G

def canonical(a):
    n = len(a)
    nb = [tuple(v for v in range(n) if m >> v & 1) for m in a]
    def visit(c):
        while True:
            powers = [1 << (2*i) for i in c]
            keys = [(c[u], sum(powers[v] for v in nb[u])) for u in range(n)]
            unique = sorted(set(keys))
            rank = {key:i for i, key in enumerate(unique)}
            d = tuple(rank[key] for key in keys)
            if len(unique) == n:
                order = sorted(range(n), key=d.__getitem__)
                return tuple(sum(1 << d[v] for v in nb[u]) for u in order)
            stable = len(unique) == len(set(c))
            c = d
            if stable:
                break
        cells = [[] for _ in unique]
        for u, i in enumerate(c):
            cells[i].append(u)
        cell = min((s for s in cells if len(s) > 1), key=len)
        reps = []
        for u in cell:
            if not any((a[u] ^ a[v]) & ~((1 << u) | (1 << v)) == 0
                       for v in reps):
                reps.append(u)
        return min(visit(c[:u] + (len(cells),) + c[u+1:]) for u in reps)
    return visit(tuple(len(s) for s in nb))

def census(n):
    exe = which("geng") or which("nauty-geng")
    if exe:
        with subprocess.Popen([exe, "-q", "-c", "-t", "-D3", str(n)],
                              stdout=subprocess.PIPE) as proc:
            for line in proc.stdout:
                G = nx.from_graph6_bytes(line.strip())
                if nx.check_planarity(G)[0]:
                    yield adjacency(G)
            assert proc.wait() == 0
        return
    # Every eligible graph is obtained from a subcubic spanning tree by
    # triangle-free, planarity-preserving edge additions.
    level = [adjacency(T) for T in nx.nonisomorphic_trees(n)
             if max(dict(T.degree()).values()) <= 3]
    for m in range(n-1, 3*n//2 + 1):
        yield from level
        if m == 3*n//2:
            break
        seen, nxt = set(), []
        for a in level:
            spare = [v for v in range(n) if a[v].bit_count() < 3]
            for u, v in combinations(spare, 2):
                if a[u] >> v & 1 or a[u] & a[v]:
                    continue
                b = list(a)
                b[u] |= 1 << v
                b[v] |= 1 << u
                b = tuple(b)
                k = canonical(b)
                if k not in seen:
                    seen.add(k)
                    if nx.check_planarity(graph(b))[0]:
                        nxt.append(b)
        level = nxt

def test(a):
    n = len(a)
    sets = [0]
    for v, m in enumerate(a):
        sets += [s | (1 << v) for s in sets if not s & m]
    ports = [v for v, m in enumerate(a) if m.bit_count() < 3]
    pairs = [(u, v) for u, v in combinations(ports, 2) if not a[u] >> v & 1]
    masks = np.array(sets)
    V = ((masks[None, :] >> np.arange(n)[:, None]) & 1).astype(np.int8)
    E = np.vstack((np.ones(len(sets), dtype=np.int8), V))
    P = np.array([V[u] & V[v] for u, v in pairs], dtype=np.int8).reshape(-1, len(sets))
    R = np.vstack((E, P))
    b = np.array([8] + [3]*n)
    U = np.vstack((P, -P))
    h = np.array([2]*len(P) + [-1]*len(P), dtype=int)
    sol = linprog(np.zeros(len(sets)), A_eq=E, b_eq=b,
                  A_ub=U if len(U) else None, b_ub=h if len(U) else None,
                  method="highs-ds")
    info = (max(s.bit_count() for s in sets), len(pairs))
    if sol.status == 2:
        # For Ax <= d, x >= 0, certify y >= 0, yA >= 0, yd < 0.
        A, d = np.vstack((E, -E, U)), np.r_[b, -b, h]
        dual = linprog(np.ones(len(d)), A_ub=-A.T, b_ub=np.zeros(len(sets)),
                       A_eq=d[None, :], b_eq=[-1], method="highs-ds")
        if dual.success:
            y = np.array([max(0, round(t*10**8)) for t in dual.x], dtype=object)
            y[0] += max(0, -min(A.T @ y))
            if min(A.T @ y) >= 0 and d @ y < 0:
                return "infeasible", info, None
        return "unresolved", info, None
    if not sol.success:
        return "unresolved", info, None
    ix = np.flatnonzero(sol.x > 0)
    S = R[:, ix]
    def verify(q):
        if not q or min(q) < 0:
            return None
        D = lcm(*(x.denominator for x in q))
        w = [int(x*D) for x in q]
        if sum(w) != 8*D:
            return None
        z = S @ np.array(w, dtype=np.int64 if 8*D < 2**62 else object)
        if (list(z[:n+1]) != [8*D]+[3*D]*n or
            any(not D <= x <= 2*D for x in z[n+1:])):
            return None
        return (8*D, [(sets[i], t) for i, t in zip(ix, w) if t])
    for limit in (10000, 10**6, 10**8):
        law = verify([Fraction(float(x)).limit_denominator(limit) for x in sol.x[ix]])
        if law is not None:
            return "feasible", info, law
    # Recover a more complicated basic law from its active integer equations.
    import sympy as sp
    vals = S @ sol.x[ix]
    target = np.r_[b, np.rint(vals[n+1:]).astype(int)]
    active = np.r_[np.ones(n+1, dtype=bool),
                   (abs(vals[n+1:]-1) < 1e-7) | (abs(vals[n+1:]-2) < 1e-7)]
    answers = sp.linsolve((sp.Matrix(S[active].tolist()),
                           sp.Matrix(target[active].tolist())))
    for answer in answers:
        if all(x.is_Rational for x in answer):
            law = verify([Fraction(int(x.p), int(x.q)) for x in answer])
            if law is not None:
                return "feasible", info, law
    return "unresolved", info, None

for n in (11, 12):
    start = monotonic()
    counts, by_size, alpha_hist = Counter(), Counter(), Counter()
    flagged, example = [], None
    max_pairs = 0
    for i, a in enumerate(census(n), 1):
        status, (alpha, k), law = test(a)
        counts[status] += 1
        by_size[(sum(m.bit_count() for m in a)//2, status)] += 1
        alpha_hist[alpha] += 1
        max_pairs = max(max_pairs, k)
        if status != "feasible":
            g6 = nx.to_graph6_bytes(graph(a), header=False).strip().decode()
            flagged.append((status, g6))
            if len(flagged) <= 10:
                print("FLAG", n, status, repr(g6), edges(a), flush=True)
        elif law[0] == 8 and k >= 3:
            score = (alpha, -min(k, 8), len(law[1]))
            if example is None or score < example[0]:
                example = (score, edges(a), k, law)
        if i % 2000 == 0:
            print("progress", n, i, dict(counts), round(monotonic()-start, 1), flush=True)
    print("CENSUS", n, dict(counts), "by_edges", sorted(by_size.items()),
          "alpha", sorted(alpha_hist.items()), "max_pairs", max_pairs, flush=True)
    print("EXAMPLE (score, edges, tested pairs, (denominator, mask/multiplicity))",
          example, flush=True)
    if flagged:
        print("FLAGGED_Z85", n, base64.b85encode(zlib.compress(
            json.dumps(flagged).encode())).decode(), flush=True)
```
