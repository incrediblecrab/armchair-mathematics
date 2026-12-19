```python
from itertools import combinations
from collections import Counter
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()
N = 25
V = range(N)
pairs = list(combinations(V, 2))
pool = IDPool()
s = Solver(name="g4")
add = s.add_clause
R = [[0] * N for _ in V]
O = [[0] * N for _ in V]
D = {}
for i, j in pairs:
    R[i][j] = R[j][i] = pool.id()
for i, j in pairs:
    d = D[i, j] = pool.id()
    # d: all common red neighbours lie outside (i,j).
    for u, v, direction in ((i, j, d), (j, i, -d)):
        o = O[u][v] = pool.id()
        add([-o, R[i][j]])
        add([-o, direction])
        add([-R[i][j], -direction, o])

# A red MC4 exists iff some pair has a common red neighbour on both arcs.
# A red triangle i<j<k therefore has directions i->j->k->i.
for i, j, k in combinations(V, 3):
    add([-R[i][j], -R[j][k], -D[i, k]])
    add([-R[i][j], -R[i][k], D[j, k]])
    add([-R[i][k], -R[j][k], D[i, j]])

# Exact standard AP8: E_t(i,j) means that ij can be the last edge of
# a t-edge traversal starting at the leftmost vertex. The next edge
# moves inward in the same column at even t, in the same row at odd t.
prev = {(i, j): -R[i][j] for i, j in pairs}
for t in range(2, 8):
    cur = {}
    for fixed in V:
        line = ([(i, fixed) for i in range(fixed)] if t % 2 == 0
                else [(fixed, j) for j in range(N-1, fixed, -1)])
        seen = 0
        for e in line:
            if seen:
                if t == 7:
                    add([-seen, R[e[0]][e[1]]])
                else:
                    z = cur[e] = pool.id()
                    add([-seen, R[e[0]][e[1]], z])
            if e in prev:
                if not seen:
                    seen = prev[e]
                else:
                    h = pool.id()
                    add([-seen, h])
                    add([-prev[e], h])
                    seen = h
    prev = cur

# Exact prefix threshold counters for the incoming and outgoing red
# neighbour classes. Each class is a blue clique, hence has size <=7.
# A saturated vertex has exactly seven neighbours in each class.
sat = [pool.id() for _ in V]
deficits = []
for v in V:
    for outgoing in (False, True):
        seq = [i for i in V if i != v]
        bits = [O[v][i] if outgoing else O[i][v] for i in seq]
        pref = [[]]
        for x in bits:
            old = pref[-1]
            new = [pool.id() for _ in range(min(7, len(old) + 1))]
            if len(old) == 7:
                add([-old[6], -x])
            for h, z in enumerate(new):
                a = old[h] if h < len(old) else 0
                b = old[h-1] if h else 0
                if a:
                    add([-a, z])
                add(([-b] if b else []) + [-x, z])
                add([-z] + ([a] if a else []) + [x])
                if b:
                    add([-z] + ([a] if a else []) + [b])
            pref.append(new)
        full = pref[-1][6]
        add([-sat[v], full])
        deficits.extend(-z for z in pref[-1])

        # Two endpoint extensions of a full class q1<...<q7:
        # x<q1 forces xq7 red; q4<x<q5 forces q4x red.
        for ix, x in enumerate(seq):
            before = pref[ix]
            for ip, p in enumerate(seq):
                if p > x and len(pref[ip+1]) >= 7:
                    add([-full, bits[ix]] + ([before[0]] if before else []) +
                        [-bits[ip], -pref[ip+1][6], R[x][p]])
                if p < x and len(pref[ip+1]) >= 4:
                    add([-full, bits[ix]] + ([before[4]] if len(before) >= 5 else []) +
                        [-bits[ip], -pref[ip+1][3], R[x][p]])

# The sum of the 50 class deficits is 25*14 - 2*e_red <= 8.
s.append_formula(CardEnc.atmost(deficits, bound=8, vpool=pool,
                                encoding=EncType.totalizer).clauses)

def certify(model):
    positive = {x for x in model if x > 0}
    red = [[R[i][j] in positive for j in V] for i in V]
    rc = sum(red[a][b] and red[b][c] and red[c][d] and red[d][a]
             for a, b, c, d in combinations(V, 4))
    bc = sum(not (red[a][h] or red[b][h] or red[b][g] or red[c][g]
                  or red[c][f] or red[d][f] or red[d][e])
             for a, b, c, d, e, f, g, h in combinations(V, 8))
    mask = sum(1 << t for t, (i, j) in enumerate(pairs) if red[i][j])
    print("CANDIDATE lex-pair little-endian red mask", hex(mask),
          "MC4", rc, "/", comb(N, 4), "AP8", bc, "/", comb(N, 8), flush=True)
    assert rc == bc == 0

def gaps(T):
    a, b, c = T
    return (b-a-1, c-b-1, N-1-c+a)

remaining = []
pre = []
for T in combinations(V, 3):
    caps = [min(6, 22-g) for g in gaps(T)]
    # The three disjoint double-attachment sets total >=14; each is
    # outside its pair's forbidden gap and has at most six outsiders.
    if sum(caps) < 14:
        pre.append(T)
    else:
        remaining.append(T)
assert len(pre) + len(remaining) == 2300
print("arc/count exclusions", len(pre), "remaining", len(remaining),
      "vars", pool.top, "clauses", s.nof_clauses(), flush=True)

remaining.sort(key=lambda T: (-max(gaps(T)), T))
solved = []
cores = set()
attempts = Counter()
found = False
for budget in (100, 500, 3000, 20000, 100000):
    nxt = []
    for pos, T in enumerate(remaining):
        if monotonic() - start > 259:
            nxt.extend(remaining[pos:])
            break
        a, b, c = T
        cube = [sat[a], sat[b], sat[c], R[a][b], R[b][c], R[a][c]]
        key = frozenset(cube)
        if any(co <= key for co in cores):
            solved.append(T)
            attempts["core reuse"] += 1
            continue
        s.conf_budget(budget)
        ans = s.solve_limited(assumptions=cube)
        if ans is True:
            print("SAT triangle", tuple(i+1 for i in T), flush=True)
            certify(s.get_model())
            found = True
            break
        if ans is False:
            solved.append(T)
            co = frozenset(s.get_core() or [])
            if len(co) < len(cube):
                cores.add(co)
            attempts["solver UNSAT"] += 1
        else:
            nxt.append(T)
            attempts["UNKNOWN calls"] += 1
    remaining = nxt
    print("budget", budget, "arc-excluded", len(pre), "SAT-excluded", len(solved),
          "open", len(remaining), "calls", dict(attempts),
          "seconds", round(monotonic()-start, 1), flush=True)
    if found or not remaining or monotonic()-start > 259:
        break
if not found:
    assert len(pre) + len(solved) + len(remaining) == 2300
    print("excluded by largest cyclic gap", sorted(Counter(max(gaps(T)) for T in pre+solved).items()))
    print("open by largest cyclic gap", sorted(Counter(max(gaps(T)) for T in remaining).items()))
    for name, group in (("open", remaining), ("SAT-excluded", solved)):
        if len(group) <= 100:
            print(name, [tuple(i+1 for i in T) for T in group])
print("conflicts", s.accum_stats()["conflicts"])
s.delete()
```
