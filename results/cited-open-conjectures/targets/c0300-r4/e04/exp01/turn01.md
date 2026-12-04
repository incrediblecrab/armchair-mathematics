```python
import time, shutil, importlib.util
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
print("Available generators:", {s: shutil.which(s) for s in
      ("plantri", "geng", "nauty-geng", "multig", "nauty-multig") if shutil.which(s)},
      "optional modules:", [s for s in ("igraph", "pynauty", "highspy")
                            if importlib.util.find_spec(s)], flush=True)

class Budget(Exception):
    pass

def clock():
    if time.monotonic() - start > 265:
        raise Budget

def edge(u, v):
    return (u, v) if u < v else (v, u)

def canonical(E):
    n = 1 + max(max(e) for e in E)
    adj = [[] for _ in range(n)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)
    best = None
    def visit(P):
        nonlocal best
        while True:
            col = [0] * n
            for i, cell in enumerate(P):
                for v in cell:
                    col[v] = i
            Q = []
            for cell in P:
                buckets = defaultdict(list)
                for v in cell:
                    buckets[tuple(sorted(col[u] for u in adj[v]))].append(v)
                Q.extend(buckets[k] for k in sorted(buckets))
            if len(Q) == len(P):
                break
            P = Q
        choices = [(len(c), i) for i, c in enumerate(P) if len(c) > 1]
        if not choices:
            key = tuple(sorted(edge(col[u], col[v]) for u, v in E))
            if best is None or key < best:
                best = key
            return
        _, i = min(choices)
        for v in P[i]:
            visit(P[:i] + [[v], [u for u in P[i] if u != v]] + P[i+1:])
    visit([list(range(n))])
    return best

@lru_cache(None)
def kernel_info(K):
    mult = Counter(K)
    B = tuple(sorted(mult))
    idx = {e:i for i, e in enumerate(B)}
    G = nx.Graph()
    for (u, v), m in mult.items():
        G.add_edge(u, v, m=m)
    gm = nx.algorithms.isomorphism.GraphMatcher(
        G, G, edge_match=lambda a, b: a["m"] == b["m"])
    perms = sorted({tuple(idx[edge(f[u], f[v])] for u, v in B)
                    for f in gm.isomorphisms_iter()})
    triangles = [(idx[u,v], idx[u,z], idx[v,z])
                 for u, v in B for z in G[u] if z > v and (v,z) in idx]
    opts = [tuple(t for t in combinations_with_replacement(range(3), mult[e])
                  if len(t) == 1 or t[0] + t[1] >= 2) for e in B]
    return B, mult, perms, triangles, opts

def next_layer(old, k):
    # An open ear attaches to interiors of two kernel edges, possibly
    # twice to the same edge. The first cycle plus ear is the theta kernel.
    found, nonplanar = set(), set()
    for K in sorted(old):
        clock()
        B, mult, perms, _, _ = kernel_info(K)
        for i, (a, b) in enumerate(B):
            for j in range(i, len(B)):
                if any(tuple(sorted((p[i], p[j]))) < (i,j) for p in perms):
                    continue
                c, d = B[j]
                for same_edge in ((True, False) if i == j and mult[B[i]] > 1
                                  else (i == j,)):
                    E = list(K)
                    E.remove(B[i])
                    if same_edge:
                        E.extend([(a,k), (k,k+1), (k,k+1), (b,k+1)])
                    else:
                        E.remove(B[j])
                        E.extend([(a,k), (b,k), (c,k+1), (d,k+1), (k,k+1)])
                    key = canonical(E)
                    if key not in found and key not in nonplanar:
                        (found if nx.check_planarity(nx.Graph(key))[0]
                         else nonplanar).add(key)
    return found

def expansions(K, k, n):
    B, _, perms, triangles, opts = kernel_info(K)
    m = len(B)
    lo, hi = [0]*(m+1), [0]*(m+1)
    for i in reversed(range(m)):
        lo[i] = lo[i+1] + min(map(sum, opts[i]))
        hi[i] = hi[i+1] + max(map(sum, opts[i]))
    s = [None]*m
    def gen(i, left):
        if not lo[i] <= left <= hi[i]:
            return
        if i < m:
            for t in opts[i]:
                s[i] = t
                yield from gen(i+1, left-sum(t))
            return
        if any(s[a][0] == s[b][0] == s[c][0] == 0 for a,b,c in triangles):
            return
        sig = tuple(s)
        if any(tuple(s[j] for j in p) < sig for p in perms):
            return
        E, nxt = [], k
        for (u,v), ts in zip(B,s):
            for t in ts:
                path = [u, *range(nxt, nxt+t), v]
                nxt += t
                E.extend(zip(path, path[1:]))
        assert nxt == n
        yield E
    yield from gen(0, n-k)

def maximal_masks(adj):
    n = len(adj)
    full = (1 << n)-1
    comp = [full ^ ((1<<v) | adj[v]) for v in range(n)]
    def bk(R, P, X):
        if not P | X:
            yield R
            return
        bit = (P|X) & -(P|X)
        cand = P & ~comp[bit.bit_length()-1]
        while cand:
            b = cand & -cand
            cand ^= b
            a = comp[b.bit_length()-1]
            yield from bk(R|b, P&a, X&a)
            P ^= b
            X |= b
    return list(bk(0, full, 0))

def mwis(adj, w):
    @lru_cache(None)
    def f(S):
        if not S:
            return 0
        b = S & -S
        v = b.bit_length()-1
        return max(f(S^b), w[v]+f((S^b)&~adj[v]))
    return f((1 << len(adj))-1)

def integers(values):
    fs = [Fraction(float(x)).limit_denominator(100000) for x in values]
    d = lcm(*(x.denominator for x in fs))
    return [int(x*d) for x in fs], d

def solve(n, E):
    adj = [0]*n
    for u,v in E:
        assert u != v and not adj[u] & (1<<v)
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    assert max(x.bit_count() for x in adj) <= 3
    assert all(not (adj[u]&adj[v]) for u,v in E)
    masks = maximal_masks(adj)
    alpha = max(s.bit_count() for s in masks)
    if 8*alpha < 3*n:
        assert mwis(adj, [1]*n) == alpha
        print("INDEPENDENCE COUNTEREXAMPLE", n, sorted(E), alpha, flush=True)
        raise SystemExit
    if 8*alpha == 3*n:
        return None
    A = ((np.asarray(masks, dtype=np.int64)[:,None] >> np.arange(n)) & 1)
    r = linprog(-np.ones(n), A_ub=A, b_ub=np.ones(len(masks)), method="highs-ds")
    if not r.success:
        raise RuntimeError((r.message, E))
    w, D = integers(r.x)
    y, H = integers(-r.ineqlin.marginals)
    assert min(w) >= 0 and min(y) >= 0
    assert all(sum(w[v] for v in range(n) if s>>v & 1) <= D for s in masks)
    cover = [(s,z) for s,z in zip(masks,y) if z]
    assert all(not any((s>>u & 1) and (s>>v & 1) for u,v in E) for s,z in cover)
    marg = [sum(z for s,z in cover if s>>v & 1) for v in range(n)]
    assert min(marg) >= H
    q = Fraction(sum(w),D)
    assert q == Fraction(sum(y),H)
    if 3*q > 8:
        M = mwis(adj,w)
        assert 8*M < 3*sum(w)
        print("FRACTIONAL COUNTEREXAMPLE", {"n":n, "edges":sorted(E),
              "alpha":alpha, "w":w, "M":M, "total":sum(w), "chi_f":str(q)},
              flush=True)
        raise SystemExit
    assert 8*min(marg) >= 3*sum(y)
    return q, alpha, w, D, [(hex(s),z) for s,z in cover], sum(y)

layers = {2:{((0,1),)*3}}
last = 3
record = Fraction(0)
try:
    for n in range(4,25):
        hist, tight = Counter(), 0
        if n % 2 == 0:
            layers[n] = next_layer(layers[n-2], n-2)
            print("PLANAR KERNELS", n, len(layers[n]), flush=True)
        for k in sorted(layers):
            for K in sorted(layers[k]):
                clock()
                for E in expansions(K,k,n):
                    clock()
                    out = solve(n,E)
                    if out is None:
                        tight += 1
                        continue
                    q, alpha, w, D, cover, total = out
                    hist[q] += 1
                    if q > record:
                        record = q
                        print("NEW NON-TIGHT MAX", {"n":n,"alpha":alpha,
                              "chi_f":str(q),"edges":sorted(E),"w":w,
                              "weight_capacity":D,"mask_multiplicities":cover,
                              "total_multiplicity":total}, flush=True)
        last = n
        print("EXHAUSTED", n, "non-tight", sum(hist.values()), "tight skipped", tight,
              "exact chi_f histogram", {str(q):hist[q] for q in sorted(hist)},
              "seconds", round(time.monotonic()-start,1), flush=True)
except Budget:
    print("BUDGET: last fully exhausted order", last, "partial order", n,
          "partial non-tight certified", sum(hist.values()),
          "partial tight skipped", tight, flush=True)
```
