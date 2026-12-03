```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import lcm, prod
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog

deadline = monotonic() + 275

def clock():
    if monotonic() >= deadline:
        raise TimeoutError

def pair(a, b):
    return (a, b) if a <= b else (b, a)

em = nx.algorithms.isomorphism.categorical_edge_match("k", 0)

def support(edges):
    H = nx.Graph()
    for (a, b), k in Counter(edges).items():
        H.add_edge(a, b, k=k)
    return H

def next_order(parents, n):
    # Keep loops in intermediate kernels. In reverse, remove a pendant loop
    # and suppress its neighbor, or delete a nonbridge nonloop edge and
    # suppress its two ends. Both inverses preserve connectedness and planarity.
    buckets = defaultdict(list)
    result = []
    def add(edges):
        edges = tuple(sorted(pair(a, b) for a, b in edges))
        H = support(edges)
        key = tuple(sorted((H.has_edge(v, v),
                            tuple(sorted(H[v][u]["k"] for u in H[v])))
                           for v in H))
        if any(nx.is_isomorphic(H, K, edge_match=em) for K in buckets[key]):
            return
        if nx.check_planarity(H)[0]:
            buckets[key].append(H)
            result.append(edges)
    for E in parents:
        clock()
        for i, (u, v) in enumerate(E):
            rest = list(E[:i] + E[i+1:])
            a, b = n-2, n-1
            add(rest + [(u,a), (a,b), (a,b), (b,v)])
            add(rest + [(u,a), (a,v), (a,b), (b,b)])
            for j in range(i+1, len(E)):
                w, z = E[j]
                add(list(E[:i] + E[i+1:j] + E[j+1:]) +
                    [(u,a), (a,v), (w,b), (b,z), (a,b)])
    return sorted(result)

triples = [x for x in range(256) if x.bit_count() == 3]
ALL = (1 << len(triples)) - 1
# Relation codes: 1 = direct, 2 = length two, 3 = length three,
# 4 = require both the length-two and length-three inequalities.
def allowed(r, t, d):
    return (t == 0 if r == 1 else t >= d if r == 2
            else t <= 2*d if r == 3 else d <= t <= 2*d)

compat = {r: [sum(1 << j for j, y in enumerate(triples)
                   if allowed(r, (x & y).bit_count(), 1))
              for x in triples] for r in range(1, 5)}

def integral_atoms(n, pairs, rel):
    # A fast source of candidate integer solutions of the branch-subset LP.
    adj = [[] for _ in range(n)]
    dom = [ALL]*n
    direct = None
    for (u,v), r in zip(pairs, rel):
        adj[u].append((v,r))
        adj[v].append((u,r))
        if r == 1:
            direct = (u,v)
    if direct is None:
        dom[0] = 1
    else:
        u,v = direct
        dom[u] = 1 << triples.index(7)
        dom[v] = 1 << triples.index(56)
    budget = 100
    chosen = [-1]*n
    def dfs(ds, pending):
        nonlocal budget
        if not pending:
            return True
        if budget <= 0:
            return False
        budget -= 1
        u = min(pending, key=lambda x: ds[x].bit_count())
        rest = pending - {u}
        opts = ds[u]
        while opts and budget >= 0:
            bit = opts & -opts
            opts ^= bit
            j = bit.bit_length()-1
            ns = ds.copy()
            for v,r in adj[u]:
                if v in rest:
                    ns[v] &= compat[r][j]
                    if not ns[v]:
                        break
            else:
                chosen[u] = triples[j]
                if dfs(ns, rest):
                    return True
            if budget == 0:
                break
        return False
    if not dfs(dom, set(range(n))):
        return None
    return Counter(sum(1 << v for v,x in enumerate(chosen) if x >> c & 1)
                   for c in range(8))

def check_atoms(n, pairs, rel, atoms, d):
    def mass(mask):
        return sum(a for s,a in atoms.items() if s & mask == mask)
    assert d > 0 and all(a >= 0 for a in atoms.values())
    assert mass(0) == 8*d
    assert all(mass(1 << v) == 3*d for v in range(n))
    assert all(allowed(r, mass((1 << u) | (1 << v)), d)
               for (u,v),r in zip(pairs,rel))

def feasible(n, pairs, rel, stats):
    atoms = integral_atoms(n, pairs, rel)
    if atoms is not None:
        check_atoms(n, pairs, rel, atoms, 1)
        stats["integer_witnesses"] += 1
        return True
    masks = np.arange(1 << n)
    for (u,v),r in zip(pairs,rel):
        if r == 1:
            masks = masks[((masks >> u) & (masks >> v) & 1) == 0]
    V = (masks >> np.arange(n)[:,None]) & 1
    eq = np.vstack((np.ones(len(masks)), V))
    ub, rhs = [], []
    for (u,v),r in zip(pairs,rel):
        both = V[u]*V[v]
        if r in (2,4):
            ub.append(-both)
            rhs.append(-1)
        if r in (3,4):
            ub.append(both)
            rhs.append(2)
    res = linprog(np.zeros(len(masks)), A_eq=eq, b_eq=[8]+[3]*n,
                  A_ub=ub or None, b_ub=rhs or None, method="highs-ds")
    if res.status == 2:
        return False   # Not evidence against an actual graph without a dual.
    if not res.success:
        raise RuntimeError(res.message)
    x = {int(s): Fraction(float(a)).limit_denominator(10**7)
         for s,a in zip(masks,res.x) if a > 0}
    d = lcm(*(a.denominator for a in x.values()))
    check_atoms(n, pairs, rel, {s:int(d*a) for s,a in x.items()}, d)
    stats["rational_witnesses"] += 1
    stats["max_verified_denominator"] = max(stats["max_verified_denominator"], d)
    return True

def certify_failure(n, pairs, lengths):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for (u,v), bundle in zip(pairs,lengths):
        for k in bundle:
            path = [u] + list(range(len(G), len(G)+k-1)) + [v]
            for a,b in zip(path,path[1:]):
                assert a != b and not G.has_edge(a,b)
                G.add_edge(a,b)
    N = len(G)
    assert max(dict(G.degree()).values()) <= 3
    assert not any(nx.triangles(G).values()) and nx.check_planarity(G)[0]
    sets = list(nx.find_cliques(nx.complement(G)))
    M = np.zeros((len(sets),N))
    for i,S in enumerate(sets):
        M[i,S] = 1
    res = linprog(-np.ones(N), A_ub=M, b_ub=np.ones(len(sets)),
                  bounds=(0,None), method="highs-ds")
    if not res.success:
        raise RuntimeError(res.message)
    f = [Fraction(float(t)).limit_denominator(10**7) for t in res.x]
    d = lcm(*(x.denominator for x in f))
    w = [int(x*d) for x in f]
    closed = [(1<<v) | sum(1<<u for u in G[v]) for v in range(N)]
    @lru_cache(None)
    def mwis(s):
        if not s:
            return 0
        bit = s & -s
        v = bit.bit_length()-1
        return max(mwis(s^bit), w[v]+mwis(s & ~closed[v]))
    A = mwis((1<<N)-1)
    W = sum(w)
    D = 3*W-8*A
    assert min(w) >= 0 and A == max(sum(w[v] for v in S) for S in sets)
    if D <= 0:
        raise ArithmeticError(("Uncertified LP outcome", pairs, lengths, w, W, A))
    print("CERTIFIED COUNTEREXAMPLE", {"order":N, "edges":sorted(G.edges()),
          "weights_in_vertex_order":w, "W":W, "A":A, "D":D}, flush=True)
    raise SystemExit

def search_kernel(E, stats):
    H = support(E)
    n = len(H)
    pairs = sorted(set(E))
    m = len(pairs)
    idx = {p:i for i,p in enumerate(pairs)}
    mult = [E.count(p) for p in pairs]
    perms = sorted({tuple(idx[pair(g[u],g[v])] for u,v in pairs)
                    for g in nx.isomorphism.GraphMatcher(H,H,edge_match=em)
                    .isomorphisms_iter()})
    triangles = []
    for a,b,c in combinations(range(n),3):
        q = [(a,b),(a,c),(b,c)]
        if all(e in idx for e in q):
            triangles.append(sum(1<<idx[e] for e in q))
    seen = set()
    for D in range(1<<m):
        if D in seen or any(D & t == t for t in triangles):
            continue
        clock()
        direct = [i for i in range(m) if D >> i & 1]
        images = [sum(1<<p[i] for i in direct) for p in perms]
        seen.update(images)
        stab = [p for p,im in zip(perms,images) if im == D]
        # A bundle with a direct edge must have all other paths of length 3.
        # Each nondirect bundle has mult[i]+1 multisets of lengths {2,3}.
        orb_sum = 0
        for p in stab:
            unused = {i for i in range(m) if not (D>>i & 1)}
            z = 1
            while unused:
                i = next(iter(unused))
                z *= mult[i]+1
                while i in unused:
                    unused.remove(i)
                    i = p[i]
            orb_sum += z
        assert orb_sum % len(stab) == 0
        count = orb_sum // len(stab)
        stats["valid_expansion_orbits"] += count
        stats["direct_pattern_orbits"] += 1
        rel = tuple(1 if D>>i & 1 else 4 for i in range(m))
        if feasible(n,pairs,rel,stats):
            stats["orbits_certified_by_common_witness"] += count
            continue
        stats["patterns_needing_split"] += 1
        opts = [[(1,)+(3,)*(k-1)] if D>>i & 1 else
                [(2,)*j+(3,)*(k-j) for j in range(k+1)]
                for i,k in enumerate(mult)]
        actual = 0
        for L in product(*opts):
            if any(tuple(L[i] for i in p) < L for p in stab):
                continue
            clock()
            actual += 1
            r = tuple(1 if 1 in b else 4 if 2 in b and 3 in b
                      else b[0] for b in L)
            if not feasible(n,pairs,r,stats):
                certify_failure(n,pairs,L)
        assert actual == count
    stats["kernels"] += 1

parents = [((0,1),)*3, ((0,0),(0,1),(1,1))]
complete = 0
try:
    for n in (2,4,6,8):
        if n > 2:
            parents = next_order(parents,n)
        kernels = [E for E in parents if all(a != b for a,b in E)]
        stats = Counter()
        for E in kernels:
            search_kernel(E,stats)
        complete = n
        print("EXHAUSTIVE", n, dict(stats), flush=True)
except TimeoutError:
    print("Time limit; partial order not counted.", flush=True)
print("Largest completed branch order:", complete,
      "(disconnected kernels follow by taking products of component distributions)")
```
