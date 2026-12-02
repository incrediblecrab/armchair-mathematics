```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

trees = np.load(Path("marked_heavy_trees_v37p_5fw.npz"))["survivors"].tolist()
assert len(trees) == 90
V = tuple(range(11))
X, Y, z = V[:5], V[5:10], 10
R, C = (z,) + Y, (z,) + X
# Work directly on digraph vertices. The two split copies of z are
# identified, not connected by an arc. No matching of identity edges is needed.
unknown = [(u, v) for u in V for v in V if u != v and (u in X or v in Y)]
num = {e: i+1 for i, e in enumerate(unknown)}
heavybit = {(u, v): 1 << (6*i+j) for i, u in enumerate(R)
            for j, v in enumerate(C) if u != v}

def mask(edges):
    return sum(1 << (num[e]-1) for e in edges)

lowout = [mask(e for e in unknown if e[0] == u and e[1] in C) for u in X]
lowin = [mask(e for e in unknown if e[1] == v and e[0] in R) for v in Y]
matchout = [mask(e for e in unknown if e[0] == u and e[1] in Y) for u in X]
matchin = [mask(e for e in unknown if e[1] == v and e[0] in X) for v in Y]
hpools = ([mask(e for e in unknown if e[0] == u) for u in R] +
          [mask(e for e in unknown if e[1] == v) for v in C])

@lru_cache(None)
def lits(m):
    if not m:
        return ()
    b = m & -m
    return (b.bit_length(),) + lits(m ^ b)

members = [tuple(u for u in V if s >> u & 1) for s in range(1 << 11)]
U = [[sum(1 << (num[u,v]-1) for v in vs if (u,v) in num)
      for vs in members] for u in V]
H = [[sum(heavybit.get((u,v), 0) for v in vs) for vs in members] for u in V]

def capacity_word(degs):
    return sum(((1 << d)-1) << (5*i) for i,d in enumerate(degs))

# Every possible ordered nonempty cut A -> B after deleting exactly two
# vertices. Smaller deletions suffice iff a two-deletion cut exists:
# pad a smaller separator while keeping one vertex on each side.
cuts = []
nparts = 0
for s, t in combinations(V, 2):
    live = 2047 ^ (1 << s) ^ (1 << t)
    a = (live-1) & live
    while a:
        b = live ^ a
        cm = sum(U[u][b] for u in members[a])
        hm = sum(H[u][b] for u in members[a])
        a = (a-1) & live
        nparts += 1
        free = ~cm
        if any((p & free).bit_count() + bool(q & free) < 3
               for p,q in zip(lowout + lowin, matchout + matchin)):
            continue  # Some unknown arc must cross, by a low degree alone.
        cap = capacity_word([(p & free).bit_count() for p in hpools])
        cuts.append((hm, cm, cap))
assert nparts == 55 * 510
print("ordered two-deletion cuts; after low-degree screen:", nparts, len(cuts), flush=True)

def minimal_masks(masks):
    keep = []
    for m in sorted(masks, key=int.bit_count):
        if not any((k & m) == k for k in keep):
            keep.append(m)
    return keep

def certificate(arcs):
    arcs = set(arcs)
    Slist = [s for k in range(3) for s in combinations(V,k)]
    assert len(Slist) == 67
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
    for s in Slist:
        live = set(V).difference(s)
        assert all(reach(u,s) == live for u in live)
        passes[len(s)] += 1
    deg = [(sum(b == v for a,b in arcs), sum(a == v for a,b in arcs)) for v in V]
    assert deg == [(4,3)]*5 + [(3,4)]*5 + [(4,4)]
    witnesses = {}
    for u,v in sorted(arcs):
        witnesses[u,v] = next(s for s in combinations(set(V)-{u,v},2)
                              if v not in reach(u,s,(u,v)))
    assert len(witnesses) == 39
    print("ARCS", sorted(arcs), "\nDEGREES (in,out)", deg,
          "\nSTRONG DELETIONS", sorted(passes.items()), "\nARC WITNESSES", witnesses, flush=True)

stats = Counter()
for idx, rows in enumerate(trees, 1):
    fixed = [(u,v) for i,u in enumerate(R) for j,v in enumerate(C) if rows[i] >> j & 1]
    assert len(fixed) == 11 and (z,z) not in fixed
    fm = sum(heavybit[e] for e in fixed)
    need = ([4-sum(a == u for a,b in fixed) for u in R] +
            [4-sum(b == v for a,b in fixed) for v in C])
    demand = capacity_word(need)
    conn = set()
    witnesses = {heavybit[e]: set() for e in fixed}
    for hm, cm, cap in cuts:
        if demand & ~cap:
            continue  # A high vertex forces an unknown arc across this cut.
        f = hm & fm
        if f == 0:
            conn.add(cm)
        elif f & (f-1) == 0:
            witnesses[f].add(cm)

    pool = IDPool(start_from=len(unknown)+1)
    cnf = []
    def card(m, k, equal=True):
        enc = CardEnc.equals if equal else CardEnc.atmost
        cnf.extend(enc(lits=list(lits(m)), bound=k, vpool=pool,
                       encoding=EncType.seqcounter).clauses)
    for p,q in zip(lowout + lowin, matchout + matchin):
        card(p | q, 3)
        card(q, 1, equal=False)
    card(sum(matchout), 2)
    for p,k in zip(hpools, need):
        card(p, k)
    cnf.extend(lits(m) for m in conn)

    with Solver(name="g4", bootstrap_with=cnf) as sat:
        stats["tested"] += 1
        if not sat.solve():
            stats["no strongly 3-connected degree completion"] += 1
            continue
        stats["has strongly 3-connected degree completion"] += 1
        if not all(witnesses.values()):
            stats["missing a heavy cut after degree screen"] += 1
            continue
        for opts in witnesses.values():
            # A selected cut forbids all its unknown crossing arcs.
            # Its only fixed crossing is the particular heavy arc.
            choose = []
            for m in minimal_masks(opts):
                w = pool.id()
                choose.append(w)
                for v in lits(m):
                    sat.add_clause([-w,-v])
            sat.add_clause(choose)
        if sat.solve():
            pos = {v for v in sat.get_model() if v > 0}
            certificate(fixed + [e for e in unknown if num[e] in pos])
            stats["hit"] += 1
            break
        stats["joint heavy criticality UNSAT"] += 1
print("RESULT", dict(stats), flush=True)
```
