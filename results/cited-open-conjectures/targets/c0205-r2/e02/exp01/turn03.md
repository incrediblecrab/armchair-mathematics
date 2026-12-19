```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Regenerate the marked trees in this run; no files from earlier runs are needed.
def rooted(G, v, parent, mark):
    kids = sorted((rooted(G, w, v, mark) for w in G[v] if w != parent),
                  key=lambda p: p[0])
    return (("[" if v == mark else "(") + "".join(c for c, _ in kids) + ")",
            [v] + [w for _, order in kids for w in order])

templates = set()
for G in nx.nonisomorphic_trees(12):
    if max(dict(G.degree()).values()) > 4:
        continue
    col = nx.bipartite.color(G)
    if sum(col.values()) != 6:
        continue
    for side in (0, 1):
        for zt in (v for v in G if col[v] == side):
            for zh in (v for v in G if col[v] != side and v not in G[zt]):
                _, order = rooted(G, zt, None, zh)
                rr = [v for v in order if col[v] == side]
                cc = [zh] + [v for v in order if col[v] != side and v != zh]
                templates.add(tuple(sum(1 << j for j,v in enumerate(cc) if v in G[u])
                                    for u in rr))
assert len(templates) == 4329

@lru_cache(None)
def capacity(inside, outside):
    ip = tuple(accumulate(inside, initial=0))
    op = tuple(accumulate(outside, initial=0))
    ans = []
    for m in range(3):
        best = -100
        for t in range(3, -1, -1):
            if all(ip[p] + op[q] <= m*min(3,q) + t*min(4,q)
                   + (2-m)*min(3,p+q) + (3-t)*min(4,p+q)
                   for p in range(len(ip)) for q in range(len(op))):
                best = m+t
                break
        ans.append(best)
    return ans

@lru_cache(None)
def half(d):
    def profile(s, bit):
        return tuple(sorted((d[i] for i in range(6) if ((s >> i) & 1) == bit),
                            reverse=True))
    return np.array([capacity(profile(s, 1), profile(s, 0)) for s in range(64)],
                    dtype=np.int16)

bits = np.array([[(s >> i) & 1 for i in range(6)] for s in range(64)], dtype=np.int32)
sizes = bits.sum(axis=1)
need_size = 9 - sizes[:, None] - sizes[None, :]
trees = []
hist = Counter()
for rows in sorted(templates):
    edges = [(i,j) for i in range(6) for j in range(6) if (rows[i] >> j) & 1]
    assert len(edges) == 11 and (0,0) not in edges
    if sum(i == 0 for i,j in edges) == 4 or sum(j == 0 for i,j in edges) == 4:
        hist["z"] += 1
        continue
    fixed = edges + [(0,0)]  # Identity only for the split representation.
    rd = tuple(5 - sum(u == i for u,v in fixed) for i in range(6))
    cd = tuple(5 - sum(v == i for u,v in fixed) for i in range(6))
    L, Rhalf = half(cd), half(rd)
    mx = np.maximum.reduce([Rhalf[:, b, None] + L[None, :, a]
                            for a in range(3) for b in range(3-a)])
    er = bits @ np.array([sum(1 << k for k,(u,v) in enumerate(fixed) if u == i)
                          for i in range(6)], dtype=np.int32)
    ec = bits @ np.array([sum(1 << k for k,(u,v) in enumerate(fixed) if v == i)
                          for i in range(6)], dtype=np.int32)
    cross = er[:, None] & ec[None, :]
    valid = (need_size >= 0) & (mx >= need_size) & ((cross & (cross-1)) == 0)
    possible = int(np.bitwise_or.reduce(cross[valid], initial=0)) & 2047
    hist[possible.bit_count()] += 1
    if possible == 2047:
        trees.append(rows)
assert len(trees) == 90 and hist["z"] == 287
print("regenerated tree screen:", dict(hist), flush=True)

# From this point on use actual digraph vertices and arcs, without identity edges.
V = tuple(range(11))
X, Y, z = V[:5], V[5:10], 10
R, C = (z,) + Y, (z,) + X
unknown = [(u,v) for u in V for v in V if u != v and (u in X or v in Y)]
num = {e:i+1 for i,e in enumerate(unknown)}
heavybit = {(u,v):1 << (6*i+j) for i,u in enumerate(R)
            for j,v in enumerate(C) if u != v}

def mask(es):
    return sum(1 << (num[e]-1) for e in es)

lo = [mask(e for e in unknown if e[0] == u and e[1] in C) for u in X]
li = [mask(e for e in unknown if e[1] == v and e[0] in R) for v in Y]
mo = [mask(e for e in unknown if e[0] == u and e[1] in Y) for u in X]
mi = [mask(e for e in unknown if e[1] == v and e[0] in X) for v in Y]
low = list(zip(lo + li, mo + mi))
high = ([mask(e for e in unknown if e[0] == u) for u in R] +
        [mask(e for e in unknown if e[1] == v) for v in C])

@lru_cache(None)
def lits(m):
    if not m:
        return ()
    b = m & -m
    return (b.bit_length(),) + lits(m ^ b)

def capword(ds):
    return sum(((1 << d)-1) << (5*i) for i,d in enumerate(ds))

members = [tuple(u for u in V if (s >> u) & 1) for s in range(2048)]
U = [[mask((u,v) for v in vs if (u,v) in num) for vs in members] for u in V]
H = [[sum(heavybit.get((u,v), 0) for v in vs) for vs in members] for u in V]
cuts = []
total = 0
for s,t in combinations(V, 2):
    live = 2047 ^ (1 << s) ^ (1 << t)
    a = (live-1) & live
    while a:
        b = live ^ a
        cm = sum(U[u][b] for u in members[a])
        hm = sum(H[u][b] for u in members[a])
        a = (a-1) & live
        total += 1
        free = ~cm
        if any((p & free).bit_count() + bool(q & free) < 3 for p,q in low):
            continue
        cuts.append((hm, cm, capword((p & free).bit_count() for p in high)))
assert total == 55*510
print("ordered two-deletion cuts, cuts surviving low-degree screen:", total, len(cuts), flush=True)

def minimal_masks(ms):
    keep = []
    for m in sorted(ms, key=int.bit_count):
        if not any((k & m) == k for k in keep):
            keep.append(m)
    return keep

def certificate(es):
    arcs = set(es)
    assert len(arcs) == 39 and all(u != v for u,v in arcs)
    def reach(u, s, omit=None):
        seen, todo = {u}, [u]
        while todo:
            a = todo.pop()
            for b in V:
                if b not in seen and b not in s and (a,b) != omit and (a,b) in arcs:
                    seen.add(b)
                    todo.append(b)
        return seen
    passes = Counter()
    for k in range(3):
        for s in combinations(V,k):
            live = set(V).difference(s)
            assert all(reach(u,s) == live for u in live)
            passes[k] += 1
    assert sum(passes.values()) == 67
    deg = [(sum(b == v for a,b in arcs), sum(a == v for a,b in arcs)) for v in V]
    assert deg == [(4,3)]*5 + [(3,4)]*5 + [(4,4)]
    wit = {(u,v):next(s for s in combinations([w for w in V if w not in (u,v)],2)
                      if v not in reach(u,s,(u,v))) for u,v in sorted(arcs)}
    print("ARCS", sorted(arcs), "\nDEGREES (in,out)", deg,
          "\nSTRONG DELETIONS", dict(passes), "\nARC DELETION WITNESSES", wit, flush=True)

stats = Counter()
individual = Counter()
for idx, rows in enumerate(trees, 1):
    fixed = [(u,v) for i,u in enumerate(R) for j,v in enumerate(C) if (rows[i] >> j) & 1]
    assert len(fixed) == 11 and (z,z) not in fixed
    fm = sum(heavybit[e] for e in fixed)
    need = ([4-sum(a == u for a,b in fixed) for u in R] +
            [4-sum(b == v for a,b in fixed) for v in C])
    demand = capword(need)
    conn = set()
    witnesses = {heavybit[e]: set() for e in fixed}
    for hm, cm, cap in cuts:
        if demand & ~cap:
            continue
        f = hm & fm
        if not f:
            conn.add(cm)
        elif not (f & (f-1)):
            witnesses[f].add(cm)

    pool = IDPool(start_from=len(unknown)+1)
    cnf = []
    def card(m, k, equal=True):
        enc = CardEnc.equals if equal else CardEnc.atmost
        cnf.extend(enc(lits=list(lits(m)), bound=k, vpool=pool,
                       encoding=EncType.seqcounter).clauses)
    for p,q in low:
        card(p | q, 3)
        card(q, 1, equal=False)
    card(sum(mo), 2)
    for p,k in zip(high, need):
        card(p, k)
    cnf.extend(lits(m) for m in conn)

    with Solver(name="g4", bootstrap_with=cnf) as sat:
        stats["tested"] += 1
        if not sat.solve():
            stats["no strongly 3-connected degree completion"] += 1
            continue
        stats["has strongly 3-connected degree completion"] += 1
        gates = []
        for opts in witnesses.values():
            g = pool.id()
            gates.append(g)
            choices = []
            for m in minimal_masks(opts):
                w = pool.id()
                choices.append(w)
                for v in lits(m):
                    sat.add_clause([-w,-v])
            sat.add_clause([-g] + choices)
        if sat.solve(assumptions=gates):
            pos = {v for v in sat.get_model() if v > 0}
            certificate(fixed + [e for e in unknown if num[e] in pos])
            stats["verified hit"] += 1
            break
        stats["joint heavy criticality UNSAT"] += 1
        individual[sum(sat.solve(assumptions=[g]) for g in gates)] += 1
    if idx % 30 == 0:
        print("completed", idx, "of", len(trees), flush=True)
print("RESULT", dict(stats))
print("jointly UNSAT trees by number of heavy arcs individually critical in some strong completion:",
      sorted(individual.items()))
```
