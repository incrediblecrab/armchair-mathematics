```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

V = range(14)
I = range(8)
ALL = (1 << 14) - 1
reps = [(0, 0)] + [(i, i + 1) for i in range(7)]
heavy = reps + [(j, i) for i, j in reps[1:]]
pairs = [(1 << a) | (1 << b) for a, b in combinations(V, 2)]
deletions = [0] + [1 << a for a in V] + pairs
assert len(deletions) == 106

m = np.arange(1, ALL, dtype=np.uint16)
us, ws = [], []
for s in pairs:
    u = m[((m & s) == 0) & (m != (ALL ^ s))]
    us.append(u)
    ws.append(u ^ (ALL ^ s))
U, W = np.concatenate(us), np.concatenate(ws)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def minimal_masks(a):
    kept, containing, used = [], [0] * 42, 0
    for m in sorted(map(int, np.unique(a)), key=int.bit_count):
        possible = used
        for b in bits(((1 << 42) - 1) ^ m):
            if not possible:
                break
            possible &= ~containing[b]
        if possible:
            continue
        tag = 1 << len(kept)
        kept.append(m)
        used |= tag
        for b in bits(m):
            containing[b] |= tag
    return kept

def witness_options(O, T, cells):
    sig = np.zeros(len(U), dtype=np.uint16)
    for k, (i, j) in enumerate(heavy):
        sig |= (((U >> T[i]) & (W >> j) & 1) << k)

    opts = {d: [] for d in O}
    colcap = np.array([sum(i != j for i in O) - (4 - sum(v == j for _, v in heavy))
                       for j in I])
    for k in range(len(reps)):
        take = sig == (1 << k)
        u, w = U[take], W[take]
        forbidden = np.zeros(len(u), dtype=np.uint64)
        rows = np.zeros((6, len(u)), dtype=np.uint8)
        cols = np.zeros((8, len(u)), dtype=np.uint8)
        for t, (i, j) in enumerate(cells):
            x = (((u >> i) & (w >> j)) | ((u >> T[j]) & (w >> T[i]))) & 1
            forbidden |= x.astype(np.uint64) << t
            rows[O.index(i)] += x.astype(np.uint8)
            cols[j] += x.astype(np.uint8)
        col_ok = (cols <= colcap[:, None]).all(axis=0)
        for d in O:
            rowcap = np.array([4 + (i == d) for i in O])
            valid = col_ok & (rows <= rowcap[:, None]).all(axis=0)
            valid &= ((u >> d) & (w >> T[d]) & 1) == 0
            opts[d].append(minimal_masks(forbidden[valid]))
    return opts

def exact(solver, xs, n):
    for c in combinations(xs, n + 1):
        solver.add_clause([-x for x in c])
    for c in combinations(xs, len(xs) - n + 1):
        solver.add_clause(list(c))

def adjacency(E):
    g, h = [0] * 14, [0] * 14
    for a, b in E:
        g[a] |= 1 << b
        h[b] |= 1 << a
    return g, h

def reach(g, start, live):
    seen = todo = start
    while todo:
        b = todo & -todo
        new = g[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def private_cut(E, e):
    a, b = e
    g, _ = adjacency(E - {e})
    for s in pairs:
        if s & ((1 << a) | (1 << b)):
            continue
        u = reach(g, 1 << a, ALL ^ s)
        if not (u >> b) & 1:
            w = ALL ^ s ^ u
            assert [(x, y) for x, y in E if (u >> x) & (w >> y) & 1] == [e]
            return s, u
    raise AssertionError(("missing private cut", e))

prefix = [0] * 9
w_cases, connected_cases = [], []
rounds = Counter()

def solve_case(hubs, O, T, d, cells, options):
    fixed_heavy = [(T[i], j) for i, j in heavy]
    fixed = set(fixed_heavy) | {(d, T[d])}
    orbits = [((i, j), (T[j], T[i])) for i, j in cells]
    assert len(fixed) == 16 and len(set(fixed).union(*orbits)) == 100
    with Solver(name="g4") as sol:
        for i in O:
            exact(sol, [t for t, (a, b) in enumerate(cells, 1) if a == i], 3 - (i == d))
        for j in I:
            exact(sol, [t for t, (a, b) in enumerate(cells, 1) if b == j],
                  4 - sum(b == j for a, b in heavy))
        if not sol.solve():
            return
        prefix[0] += 1
        p = len(cells)
        for k, masks in enumerate(options):
            selectors = []
            for mask in masks:
                p += 1
                selectors.append(p)
                for t in bits(mask):
                    sol.add_clause([-p, -(t + 1)])
            sol.add_clause(selectors)
            if not sol.solve():
                return
            prefix[k + 1] += 1

        case = (*hubs, d)
        w_cases.append(case)
        iteration = 0
        while True:
            pos = {x for x in sol.get_model() if x > 0}
            chosen = [t for t in range(42) if t + 1 in pos]
            E = fixed.union(*(orbits[t] for t in chosen))
            g, h = adjacency(E)
            assert len(E) == 50 and all(a != b for a, b in E)
            assert all(g[v].bit_count() == (3 if v in O else 4) and
                       h[v].bit_count() == (3 if v in [T[i] for i in O] else 4)
                       for v in V)
            if iteration == 0:
                for e in fixed_heavy:
                    private_cut(E, e)
            clauses = set()
            checked = Counter()
            for s in deletions:
                live = ALL ^ s
                root = live & -live
                f, r = reach(g, root, live), reach(h, root, live)
                if f == r == live:
                    checked[s.bit_count()] += 1
                    continue
                u = f if f != live else live ^ r
                w = live ^ u
                assert not any((u >> a) & (w >> b) & 1 for a, b in E)
                clauses.add(tuple(t for t, orb in enumerate(orbits, 1)
                                  if any((u >> a) & (w >> b) & 1 for a, b in orb)))
            if not clauses:
                assert checked == {0: 1, 1: 14, 2: 91}
                cert = {e: private_cut(E, e) for e in sorted(E)}
                if not connected_cases:
                    print("HIT: H_j=j; ordinary T_j=8+rank among sorted ordinary slots.")
                    print("hubs,d:", case, "selected (i,j) cells:", [cells[t] for t in chosen])
                    print("strong deletions by size:", dict(checked), "critical arcs:", len(cert))
                    print("(tail,head): (deleted bitmask, tail-shore bitmask):",
                          {e: cert[e] for e in fixed_heavy}, flush=True)
                connected_cases.append(case)
                break
            for clause in clauses:
                sol.add_clause(list(clause))
            iteration += 1
            if not sol.solve():
                break
        rounds[iteration] += 1

for hubs in combinations(range(1, 8), 2):
    O = [i for i in I if i not in hubs]
    T = [i if i in hubs else 8 + O.index(i) for i in I]
    cells = [(i, j) for i in O for j in I if i != j]
    options = witness_options(O, T, cells)
    for d in O:
        solve_case(hubs, O, T, d, cells, options[d])
    print("through hubs", hubs, "degree/representative-prefix counts:", prefix,
          "all-witness cases:", len(w_cases), "connected hits:", len(connected_cases), flush=True)

print("FINAL: 126 cases; prefix order", reps, "prefix counts", prefix)
print("all-witness cases (hub1,hub2,d):", w_cases)
print("connected cases:", connected_cases, "connectivity refinement rounds:", dict(rounds))
```
