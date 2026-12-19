```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
from math import lcm
import base64, zlib, time
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i, j) for i, row in enumerate(A)
                     for j in range(i) if row >> j & 1)
    return G

def alpha_oracle(A):
    @cache
    def alpha(M):
        if not M:
            return 0
        bit = M & -M
        rest = M ^ bit
        return max(alpha(rest), 1 + alpha(rest & ~A[bit.bit_length()-1]))
    return alpha

def invariant(A):
    N = [[j for j in range(len(A)) if row >> j & 1] for row in A]
    c = [len(ns) for ns in N]
    for _ in range(4):
        c = [hash((c[i], tuple(sorted(c[j] for j in ns)))) for i, ns in enumerate(N)]
    return tuple(sorted(c))

@cache
def census(n, a, m):
    # All planar triangle-free subcubic graphs, including disconnected residuals.
    # The quoted independence-number theorem is used only as a necessary filter.
    if m < 0 or m > min(n*(n-1)//2, 3*n//2) or 8*a < 3*n or n-m > a:
        return ()
    if n == 0:
        return ((),)
    found = []
    buckets = defaultdict(list)
    for d in range(min(3, n-1, 2*m//n)+1):
        # Delete a minimum-degree vertex and its d mutually independent neighbors.
        r = n-d-1
        if 8*(a-1) < 3*r:
            continue
        full = (1 << r)-1
        lo = max(0, d-1)
        for L in range(d*lo, 2*d+1):
            for R in census(r, a-1, m-d-L):
                deg = [row.bit_count() for row in R]
                if sum(max(0, d-k) for k in deg) > L or sum(3-k for k in deg) < L:
                    continue
                openv = [i for i in range(r) if deg[i] < 3]
                options = [sum(1 << i for i in T)
                           for k in range(lo, min(2, r)+1)
                           for T in combinations(openv, k)
                           if k < 2 or not (R[T[0]] >> T[1] & 1)]
                alpha = alpha_oracle(R)
                for links in combinations_with_replacement(options, d):
                    if sum(t.bit_count() for t in links) != L:
                        continue
                    if any(not d <= deg[i]+sum(t >> i & 1 for t in links) <= 3
                           for i in range(r)):
                        continue
                    # A set containing the center has size <= a. Without the
                    # center, test every subset of >=2 of its neighbors;
                    # zero or one is already covered by alpha(R) <= a-1.
                    bad = False
                    for k in range(2, d+1):
                        for U in combinations(links, k):
                            M = full
                            for t in U:
                                M &= ~t
                            if alpha(M) > a-k:
                                bad = True
                                break
                        if bad:
                            break
                    if bad:
                        continue
                    A = list(R) + [t | (1 << (n-1)) for t in links] + [full ^ ((1 << (n-1))-1)]
                    for j, t in enumerate(links, r):
                        while t:
                            bit = t & -t
                            A[bit.bit_length()-1] |= 1 << j
                            t ^= bit
                    A = tuple(A)
                    sig = invariant(A)
                    G = graph(A)
                    if any(nx.is_isomorphic(G, Q) for Q in buckets[sig]):
                        continue
                    buckets[sig].append(G)
                    if nx.check_planarity(G)[0]:
                        found.append(A)
                alpha.cache_clear()
    return tuple(found)

cores = []
for m in range(15, 25):
    batch = [A for A in census(16, 6, m) if nx.is_connected(graph(A))]
    cores.extend(batch)
    print("core census: edges", m, "classes", len(batch),
          "elapsed", round(time.monotonic()-start, 1), flush=True)

codes = [nx.to_graph6_bytes(graph(A), header=False).strip() for A in cores]
print("core archive (base64/zlib of newline-separated graph6):",
      base64.b64encode(zlib.compress(b"\n".join(codes))).decode(), flush=True)

def indsets(A):
    def visit(M, chosen):
        if not M:
            yield chosen
            return
        bit = M & -M
        rest = M ^ bit
        yield from visit(rest, chosen)
        yield from visit(rest & ~A[bit.bit_length()-1], chosen | bit)
    return list(visit((1 << len(A))-1, 0))

def weight_certificate(G):
    n = len(G)
    A = tuple(sum(1 << j for j in G[i]) for i in range(n))
    sets = indsets(A)
    B = np.array([[(s >> i) & 1 for i in range(n)] for s in sets], dtype=int)
    sol = linprog(-np.ones(n), A_ub=B, b_ub=np.ones(len(B)), method="highs")
    assert sol.success, sol.message
    for scale in [8, 24, 120, 1000, 10000, 10**6, 10**9]:
        w = [max(0, round(float(x)*scale)) for x in sol.x]
        alpha_w = max(sum(w[i] for i in range(n) if s >> i & 1) for s in sets)
        if 8*alpha_w < 3*sum(w):
            assert nx.is_connected(G) and nx.check_planarity(G)[0]
            assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
            print("COUNTEREXAMPLE edges", sorted(G.edges()), "weights", w,
                  "all independent sets", len(sets), "alpha_w", alpha_w,
                  "weight sum", sum(w), "strict gap", 3*sum(w)-8*alpha_w, flush=True)
            return
    raise ArithmeticError("No exact separating certificate recovered")

def integerize(values):
    f = [Fraction(float(x)).limit_denominator(10**6) for x in values]
    D = lcm(*(x.denominator for x in f))
    return D, [int(x*D) for x in f]

def optimize(maxsets, B, S):
    # x is eight times the probability vector. Certify *both* LP bounds.
    sm = sum(1 << i for i in S)
    c = np.array([int(not (s & sm)) for s in maxsets])
    b = [8]+[3]*16
    sol = linprog(-c, A_eq=B, b_eq=b, method="highs")
    if not sol.success:
        assert sol.status == 2, sol.message
        return None
    D, x = integerize(sol.x)
    E, y = integerize(-sol.eqlin.marginals)
    assert min(x) >= 0 and sum(x) == 8*D
    support = [(s, k) for s, k in zip(maxsets, x) if k]
    assert all(sum(k for s, k in support if s >> i & 1) == 3*D for i in range(16))
    assert all(y[0]+sum(y[i+1] for i in range(16) if s >> i & 1) >= E*int(t)
               for s, t in zip(maxsets, c))
    p = Fraction(sum(k for s, k in support if not s & sm), 8*D)
    assert p == Fraction(8*y[0]+3*sum(y[1:]), 8*E)
    return p, (8*D, support), (E, y)

hist = Counter()
labeled = Counter()
nonplanar = Counter()
example = None
best = Fraction(2)
for A, code in zip(cores, codes):
    G = graph(A)
    sets = indsets(A)
    assert max(map(int.bit_count, sets)) == 6
    maxsets = [s for s in sets if s.bit_count() == 6]
    B = np.array([[1]+[(s >> i) & 1 for i in range(16)] for s in maxsets]).T
    if optimize(maxsets, B, ()) is None:
        weight_certificate(G)
        break
    aut = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    ports = [i for i in G if G.degree(i) <= 2]
    seen = set()
    for k in (1, 2, 3):
        for S in combinations(ports, k):
            if S in seen or any(G.has_edge(i, j) for i, j in combinations(S, 2)):
                continue
            orbit = {tuple(sorted(h[i] for i in S)) for h in aut}
            seen.update(orbit)
            F = G.copy()
            F.add_edges_from((16, i) for i in S)
            if not nx.check_planarity(F)[0]:
                nonplanar[k] += 1
                continue
            p, primal, dual = optimize(maxsets, B, S)
            hist[k, p] += 1
            labeled[k, p] += len(orbit)
            if p < best or (p == best and len(primal[1]) < len(example[3][1])):
                best = p
                example = (code.decode(), sorted(G.edges()), S, primal, dual)
            if p < Fraction(3, 8):
                weight_certificate(F)
                raise SystemExit
else:
    print("COMPLETED core classes", len(cores), "balanced", len(cores))
    for (k, p), num in sorted(hist.items()):
        print("|S|", k, "optimal avoidance", str(p), "orbits", num,
              "subsets before symmetry", labeled[k, p])
    print("nonplanar extension orbits by size", dict(nonplanar))
    print("minimum", str(best),
          "example (graph6, edges, S, (probability denominator, (mask,numerator) pairs),"
          " (dual denominator, dual numerators for [normalization, vertices 0..15]))", example)
```
