```python
from itertools import combinations, product
from collections import Counter
from math import comb, prod
from random import Random
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(20))
ALL = (1 << 20) - 1
x, p, q, y, v = 0, 1, 2, 3, 10
B = set(range(3, 10))
D = set(range(11, 20))
E = list(combinations(V, 2))
roots = {(x, y), (p, v)}
rng = Random(201105)

def edge(i, j):
    return (min(i, j), max(i, j))

def mask(vertices):
    return sum(1 << i for i in vertices)

def cut(L, R, hole):
    return {edge(i, j) for i in L for j in R} - {hole}

def rows(H):
    a = [0] * 20
    for i, j in H:
        a[i] |= 1 << j
        a[j] |= 1 << i
    return a

def feasible(H):
    a = rows(H)
    return (not H.intersection(roots)
            and max(z.bit_count() for z in a) <= 7
            and all((a[i] & a[j]).bit_count() <= 1 for i, j in roots))

first = cut({x, p, q}, B, (x, y))
reps = []
raw = labeled = 0
for yr in (0, 1):
    Rb = set(sorted(B - {y})[:4-yr]) | ({y} if yr else set())
    R = Rb | {v}
    cells = [[x], sorted({y} - Rb), sorted(B - Rb - {y}), sorted(D)]
    for occ in product(*(range(min(4, len(c)) + 1) for c in cells)):
        if sum(occ) != 4:
            continue
        multiplicity = comb(6, 4-yr) * prod(comb(len(c), n) for c, n in zip(cells, occ))
        raw += multiplicity
        L = {p}.union(*(c[:n] for c, n in zip(cells, occ)))
        H = first | cut(L, R, (p, v))
        if feasible(H):
            labeled += multiplicity
            reps.append(((yr,) + occ, multiplicity, H, L, R))
print("Fixed x,p,q,y,v; placement key = (y in R, x in L, y in L, ordinary B in L, D in L)")
print("Labeled placements before degree/codegree/root filters:", raw,
      "after:", labeled, "orbits:", len(reps))
for key, mult, seed, L, R in reps:
    print("orbit", key, "multiplicity", mult, "second cut", sorted(L), sorted(R))
print(flush=True)

ten = np.fromiter((mask(c) for c in combinations(V, 10)), dtype=np.int32, count=184756)
em = {e: mask(e) for e in E}
containing = {e: ten[(ten & m) == m] for e, m in em.items()}

def counts(H):
    # Use the largest vertex as the pivot. Even P(V) <= 19!! fits int32.
    h = rows(H)
    P = np.zeros(1 << 20, dtype=np.int32)
    P[0] = 1
    for i in V:
        n = 1 << i
        dst, src = P[n:2*n], P[:n]
        for j in range(i):
            t = 1 << j
            if not h[i] & t:
                dst.reshape(-1, 2*t)[:, t:] += src.reshape(-1, 2*t)[:, :t]
    return P

def witnesses(H, P):
    found = {}
    for e in E:
        if e in H:
            continue
        S = containing[e]
        a = P[S]
        hit = np.flatnonzero((a > 0) & (P[ALL ^ S] > 0) & (a == P[S ^ em[e]]))
        if hit.size:
            s = int(S[hit[0]])
            found[e] = (s, int(P[s]), int(P[s ^ em[e]]), int(P[ALL ^ s]))
    return found

def run(rep):
    key, mult, seed, L, R = rep
    S1, S2 = mask({x, p, q} | B), mask(L | R)
    P0 = counts(seed)  # maximal possible G in this placement
    ban = {e for e in E if e not in seed and not feasible(seed | {e})}
    flex = sorted(set(E) - seed - ban)
    pool = IDPool()
    h = {e: pool.id(("H", e)) for e in E}
    sol = Solver(name="g4")
    add = sol.add_clause
    for e in seed:
        add([h[e]])
    for e in ban:
        add([-h[e]])
    for i in V:
        lits = [h[e] for e in flex if i in e]
        cap = 7 - sum(i in e for e in seed)
        if cap < len(lits):
            sol.append_formula(CardEnc.atmost(lits, bound=cap, vpool=pool,
                                              encoding=EncType.seqcounter).clauses)
    for i, j in sorted(roots):
        for a, b in combinations(sorted(set(V) - {i, j}), 2):
            add([-h[edge(i, a)], -h[edge(j, a)], -h[edge(i, b)], -h[edge(j, b)]])

    # Require a triangle in H, without fixing its position.
    tri = []
    for t in combinations(V, 3):
        es = set(combinations(t, 2))
        if es <= seed:
            break
        if not es.intersection(ban):
            z = pool.id(("triangle", t))
            tri.append(z)
            for e in es - seed:
                add([-z, h[e]])
    else:
        add(tri)

    pm_ids = {}
    def pm(s):
        if s in pm_ids:
            return pm_ids[s]
        a = pm_ids[s] = pool.id(("PM", s))
        if not P0[s]:
            add([-a])
            return a
        vv = [i for i in V if s >> i & 1]
        inc = {i: [] for i in vv}
        for e in combinations(vv, 2):
            if e in seed:
                continue
            z = pool.id(("use", s, e))
            if e not in ban:
                add([-z, -h[e]])
            for i in e:
                inc[i].append(z)
        for zs in inc.values():
            add([-a] + zs)
            for j, k in combinations(zs, 2):
                add([-j, -k])
        return a

    for s in (S1, S2, ALL ^ S1, ALL ^ S2):
        add([pm(s)])

    def possible_matchings(s):
        if not s:
            yield ()
            return
        t = s & -s
        i = t.bit_length() - 1
        rem = s ^ t
        w = rem
        while w:
            b = w & -w
            w ^= b
            e = (i, b.bit_length()-1)
            if e in seed or not P0[rem ^ b]:
                continue
            for tail in possible_matchings(rem ^ b):
                yield tail if e in ban else (h[e],) + tail

    learned = set()
    def repair(s):
        # For each possible specific matching M outside s: break M or match s.
        a = pm(s)
        clauses = set(possible_matchings(ALL ^ s))
        if () in clauses:
            add([a])
        else:
            for c in sorted(clauses):
                add([a, *c])
        learned.add(s)

    start = monotonic()
    hist, zeros = Counter(), Counter()
    best = None
    status = "sampling bound"
    calls = bad_models = limited = 0
    while (monotonic() - start < 72 and calls < 120 and sum(hist.values()) < 20
           and len(learned) < 280):
        calls += 1
        sol.set_phases([h[e] if rng.random() < .72 else -h[e] for e in flex])
        # Every fourth call is unrestricted. Infeasible sampling assumptions
        # never count as an exclusion.
        ass = [] if calls % 4 == 1 else [
            h[e] if rng.random() < .7 else -h[e] for e in rng.sample(flex, min(6, len(flex)))
        ]
        sol.conf_budget(9000)
        sat = sol.solve_limited(assumptions=ass)
        if sat is None:
            limited += 1
            continue
        if not sat:
            if not ass:
                status = "UNSAT after blocking only individually checked positive graphs"
                break
            continue
        model = {a for a in sol.get_model() if a > 0}
        H = {e for e in E if h[e] in model}
        assert feasible(H)
        P = counts(H)
        a = P[ten]
        bad = ten[(a == 0) & (P[ALL ^ ten] > 0)]
        if len(bad):
            bad_models += 1
            chosen = rng.sample(range(len(bad)), min(8, len(bad)))
            for j in chosen:
                s = int(bad[j])
                assert s not in learned
                repair(s)
            continue

        F = witnesses(H, P)
        n_edges = 190 - len(H)
        assert all(e in F for e in roots)
        hist[(len(F), n_edges)] += 1
        zcount = int(np.count_nonzero(a == 0))
        zeros[zcount] += 1
        score = (len(F) - n_edges, len(F))
        if best is None or score > best[0]:
            best = (score, rows(H), zcount,
                    [(e, s, int(P[s]), int(P[s ^ em[e]]), int(P[ALL ^ s]))
                     for e, s in (((x, y), S1), ((p, v), S2))],
                    next((e for e in E if e not in H and e not in F), None))
        if len(F) == n_edges:
            print("COUNTEREXAMPLE H adjacency bitmasks, vertex 0 = low bit:", rows(H))
            print("All edge certificates (ten-set mask, a, a, b):", F, flush=True)
            sol.delete()
            return True
        add([-h[e] if e in H else h[e] for e in flex])

    print("orbit", key, status, "SAT calls", calls, "budget exits", limited,
          "positivity-failing models", bad_models, "distinct implications learned", len(learned))
    print("passing histogram (witnessed edges, total edges):", dict(sorted(hist.items())),
          "unmatchable ten-set histogram:", dict(sorted(zeros.items())))
    print("best ((minus removable,witnessed), H row masks, #zero ten-sets, planted triples, first removable):",
          best, flush=True)
    sol.delete()
    return False

for rep in reps:
    if run(rep):
        break
```
