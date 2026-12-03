```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from random import Random
from time import monotonic
from pysat.solvers import Glucose4

# Vertices 0..6 = A, 7..13 = B, 14 = u, 15 = v.
# Orbit representatives: A_i A_{i+d}, B_i B_{i+d}, A_i B_{i+d}.
R = range(13)
D = tuple(range(1, 4)) * 2 + tuple(range(7))
layer = (1,) * 3 + (-1,) * 3 + (0,) * 7
rng = Random(710015)

def arc(r, h, i):
    a = (7 if 3 <= r < 6 else 0) + i
    b = (7 if r >= 3 else 0) + (i + D[r]) % 7
    return (b, a) if h else (a, b)

profiles = defaultdict(list)
totals = Counter()
for X in combinations(R, 3):
    for Y in combinations([r for r in R if r not in X], 3):
        q = tuple(int(r in X) - int(r in Y) for r in R)
        p = sum(a*b for a, b in zip(q, layer))
        if p not in (-1, 0):
            continue
        matched = p == -1   # X uses vA if matched, vB otherwise.
        shared = [r for r in R if q[r] == 0]
        c = sum(r >= 6 for r in shared)
        flow = 0 if matched else -1  # X needs this many net A -> B arcs.
        if (c + flow) % 2 or not 0 <= (c + flow)//2 <= c:
            continue
        profiles[matched].append(q)
        totals[matched] += comb(c, (c + flow)//2) * 2**(7-c)

print("Labelled private/private/shared partitions and directed profiles "
      "(before phases; no symmetry division):",
      {("matched" if m else "crossed"): (len(profiles[m]), totals[m])
       for m in (True, False)}, flush=True)

def oriented_profile(q, matched):
    shared = [r for r in R if q[r] == 0]
    cross = [r for r in shared if r >= 6]
    plus_cross = set(rng.sample(cross, (len(cross) - int(not matched))//2))
    hx = {r: (int(r not in plus_cross) if r >= 6 else rng.randrange(2))
          for r in shared}
    seed = {(r, h): (0 if q[r] == 1 else 1 if q[r] == -1
                      else int(h != hx[r])) for r in R for h in (0, 1)}
    # Sum head-index minus tail-index around each permutation, modulo 7.
    vphase = [(-sum((1-2*h)*D[r] for (r, h), b in seed.items() if b == k)) % 7
              for k in (0, 1)]
    fixed = [[(14, 15), (0, 14), (15, 7*int(not matched)+vphase[0])],
             [(14, 15), (7, 14), (15, 7*int(matched)+vphase[1])]]
    return seed, fixed

def try_phases(q, matched):
    seed, fixed = oriented_profile(q, matched)
    clauses = []
    def amo(G):
        clauses.extend([-a, -b] for a, b in combinations(G, 2))
    def var(r, h, i):
        return 1 + (2*r+h)*7+i

    endpoint = defaultdict(list)
    for (r, h), k in seed.items():
        vs = [var(r, h, i) for i in range(7)]
        clauses.append(vs)
        amo(vs)
        for i, lit in enumerate(vs):
            for side, v in enumerate(arc(r, h, i)):
                endpoint[k, side, v].append(lit)
    for (k, side, v), G in endpoint.items():
        if any(e[side] == v for e in fixed[k]):
            clauses.extend([-a] for a in G)
        else:
            amo(G)

    nextvar = 183
    gap_groups = defaultdict(list)
    for r in R:
        private = bool(q[r])
        possible = range(1, 4) if private else range(7)
        indicators = dict(zip(possible, range(nextvar, nextvar+len(possible))))
        nextvar += len(possible)
        for g, lit in indicators.items():
            gap_groups[q[r], g].append(lit)
        for i in range(7):
            for j in range(7):
                # Private: absolute shift between the opposite directed copies.
                # Shared: start-index in X minus start-index in Y.
                d = (i-j) % 7
                g = min(d, (-d) % 7) if private else (d if seed[r, 0] == 0 else -d) % 7
                forbid = [-var(r, 0, i), -var(r, 1, j)]
                clauses.append(forbid + ([indicators[g]] if g in indicators else []))
    for G in gap_groups.values():
        amo(G)

    with Glucose4(bootstrap_with=clauses) as solver:
        solver.conf_budget(3000)
        status = solver.solve_limited()
        if status is not True:
            return ("UNSAT" if status is False else "budget"), None
        pos = set(solver.get_model())
    edges = [list(f) for f in fixed]
    for (r, h), k in seed.items():
        i, = [i for i in range(7) if var(r, h, i) in pos]
        edges[k].append(arc(r, h, i))
    perms = []
    for E in edges:
        assert sorted(a for a, b in E) == sorted(b for a, b in E) == list(range(16))
        perms.append(tuple(dict(E)[i] for i in range(16)))
    return "SAT", perms

def shift(i, t):
    return i if i >= 14 else 7*(i//7)+(i+t)%7

def check(perms):
    F = []
    for f in perms:
        for t in range(7):
            g = tuple(shift(f[shift(i, -t)], t) for i in range(16))
            assert all(g[i] != i and g[g[i]] != i for i in range(16))
            F.extend([g, tuple(g.index(i) for i in range(16))])
    hist = Counter()
    assert len(set(F)) == 28
    for i, j in combinations(range(len(F)), 2):
        agree = sum(a == b for a, b in zip(F[i], F[j]))
        assert agree == int((i ^ 1) != j)
        hist[agree] += 1
    return dict(sorted(hist.items()))

start = monotonic()
for m in (True, False):
    stats = Counter()
    limit = start + (105 if m else 215)
    for _ in range(1500):
        if monotonic() >= limit:
            break
        q = rng.choice(profiles[m])
        status, pair = try_phases(q, m)
        stats[status] += 1
        if pair is not None:
            print("Local witness", "matched" if m else "crossed",
                  "private X", [r for r in R if q[r] == 1],
                  "private Y", [r for r in R if q[r] == -1],
                  "permutations as images of 0..15:", pair,
                  "all 28 lines, pairwise agreement histogram:", check(pair),
                  flush=True)
            break
    print("Sampled phase searches", "matched" if m else "crossed", dict(stats),
          flush=True)
```
