```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

A, B = tuple(range(7)), tuple(range(7, 14))
V = A + B
Q = {(0, 7), (0, 8), (1, 9), (2, 10)}
H = [(b, a) for b in B for a in A]
triples = [(3, 4, 5), (1, 3, 4), (1, 2, 3)]
deletions = [frozenset(s) for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 106

# For three internally disjoint paths from a0 to t in {b2,b3},
# list their ordered A->B crossing words. No Q arc can be reused.
# A path with j forward crossings has exactly j-1 heavy crossings.
# Ignoring internal adjacency only enlarges the signature domain.
hist = Counter()
for n in (3, 4):
    for word in permutations(sorted(Q), n):
        for i, j in combinations(range(1, n), 2):
            paths = (word[:i], word[i:j], word[j:])
            hist[sum(len(p) - 1 for p in paths)] += 1
print("Relaxed ordered path signatures by number of heavy crossings:",
      dict(sorted(hist.items())), flush=True)
heavy_cap = max(hist)
assert heavy_cap == 1

def reach(x, live, rows):
    seen, todo = {x}, [x]
    while todo:
        for y in (rows[todo.pop()] & live) - seen:
            seen.add(y)
            todo.append(y)
    return seen

def search(heads, deadline):
    pool = IDPool()
    var = pool.id
    strict = var()
    E = {(x, y): var() for x in V for y in V
         if x != y and (x in B or y in A or (x, y) in Q)}
    clauses = [[E[e]] for e in sorted(Q)]

    def exactly(lits, k, guard=None):
        cs = CardEnc.equals(lits=list(lits), bound=k, vpool=pool).clauses
        clauses.extend(([-guard] + c if guard else c) for c in cs)

    # The strict switch adds the profile. With it OFF, UNSAT still
    # closes the full case; SAT only proposes a model for learning cuts.
    for x in V:
        exactly((z for (u, v), z in E.items() if u == x),
                3 if x in A else 4, strict)
        exactly((z for (u, v), z in E.items() if v == x),
                4 if x in A else 3, strict)
    exactly((E[e] for e in H), 11, strict)

    # A forest admits an order with at most one earlier neighbor per vertex.
    order = {p: var() for p in combinations(V, 2)}
    def lt(i, j):
        return order[i, j] if i < j else -order[j, i]
    for i, j, k in combinations(V, 3):
        clauses += [[-strict, -lt(i,j), -lt(j,k), lt(i,k)],
                    [-strict, lt(i,j), lt(j,k), -lt(i,k)]]
    for x in V:
        for y, z in combinations(B if x in A else A, 2):
            ey = E[max(x,y), min(x,y)]
            ez = E[max(x,z), min(x,z)]
            clauses.append([-strict, -ey, -ez, -lt(y,x), -lt(z,x)])

    U, S, W = {}, {}, {}
    for e in H:
        active = E[e]
        U[e], S[e], W[e] = ([var() for x in V] for _ in range(3))
        for u, s, w in zip(U[e], S[e], W[e]):
            clauses += [[-active, u,s,w], [-active,-u,-s],
                        [-active,-u,-w], [-active,-s,-w]]
        exactly(S[e], 2, active)
        clauses += [[-active, U[e][e[0]]], [-active, W[e][e[1]]]]
        for (x,y), z in E.items():
            if (x,y) != e:
                clauses.append([-active, -U[e][x], -W[e][y], -z])

    mark, terminal = {}, {}
    for h in heads:
        for t in (9,10):
            terminal[h,t] = var()
        for b in B:
            e = (b,h)
            m = mark[e] = var()
            clauses += [[-m, E[e]], [-m, U[e][0]], [-m] + [W[e][v] for v in B]]
            for t in (9,10):
                z, w = terminal[h,t], W[e][t]
                clauses += [[-m,-z,w], [-m,z,-w]]
        exactly((mark[b,h] for b in B), 1)

    learned = set()
    counts = Counter()
    with Minisat22(bootstrap_with=clauses) as sat:
        while monotonic() < deadline:
            sat.conf_budget(600)
            ans = sat.solve_limited(assumptions=[strict])
            full = ans is not None
            if not full:
                counts["full_probe_budget_exhausted"] += 1
                while monotonic() < deadline:
                    sat.conf_budget(1500)
                    ans = sat.solve_limited(assumptions=[-strict])
                    if ans is not None:
                        break
                if ans is None:
                    break
            if ans is False:
                return "CLOSED", dict(counts)

            pos = {v for v in sat.get_model() if v > 0}
            arcs = {e for e,z in E.items() if z in pos}
            rows = [{y for u,y in arcs if u == x} for x in V]
            rev = [{u for u,y in arcs if y == x} for x in V]
            selected = {h: next((b,h) for b in B if mark[b,h] in pos) for h in heads}
            shores = {h: {v for v in V if W[e][v] in pos} for h,e in selected.items()}
            failed = []
            for d in deletions:
                live = set(V) - d
                x = min(live)
                if reach(x,live,rows) != live or reach(x,live,rev) != live:
                    failed.append(d)

            if not failed:
                assert full, "A strong relaxed model would contradict the path-signature bound"
                cert = {}
                for x,y in sorted(arcs):
                    if len(rows[x]) == 3:
                        u, d = {x}, rows[x] - {y}
                    elif len(rev[y]) == 3:
                        d = rev[y] - {x}
                        u = set(V) - d - {y}
                    else:
                        u = {v for v in V if U[x,y][v] in pos}
                        d = {v for v in V if S[x,y][v] in pos}
                    w = set(V) - u - d
                    assert len(d) == 2 and {(i,j) for i,j in arcs if i in u and j in w} == {(x,y)}
                    cert[x,y] = (sorted(u), sorted(d), sorted(w))
                print("HIT: a_i=i, b_i=7+i; arcs", sorted(arcs),
                      "degrees (in,out)", [(len(rev[x]),len(rows[x])) for x in V],
                      "deletions passed", len(deletions), "certificates", cert, flush=True)
                return "HIT", dict(counts)

            missing = next((h for h in heads if not shores[h] & {9,10}), None)
            if missing is not None:
                # W_B has no Q entrance: b0,b1 cannot be in W since a0 is in U.
                # Deleting S_B blocks every remaining entrance to W_B.
                h, e = missing, selected[missing]
                d = frozenset(v for v in B if S[e][v] in pos)
                t = min(shores[h] & set(B))
                general = (terminal[h,9], terminal[h,10])
                kind = "no_Q_entrance"
            else:
                # Two marked W shores contain the same t. Each of their
                # distinct sole-crossing arcs must occur in ANY triple of
                # disjoint a0->t paths: at most two paths can meet its S.
                # The computed signature cap forbids two such heavy arcs.
                h,g,t = next((h,g,t) for h,g in combinations(heads,2)
                             for t in (9,10) if t in shores[h] & shores[g])
                d = next(d for d in failed if 0 not in d and t not in d
                         and t not in reach(0,set(V)-d,rows))
                general = (-terminal[h,t], -terminal[g,t])
                kind = "shared_terminal"

            live = set(V) - d
            u = reach(0,live,rows)
            w = live - u
            assert d in failed and t in w and not any(y in w for x in u for y in rows[x])
            sat.add_clause([z for (x,y),z in E.items() if x in u and y in w])
            assert general not in learned
            learned.add(general)
            sat.add_clause(list(general))
            counts[kind] += 1
        return "TIMEOUT", dict(counts)

results = Counter()
for heads in triples:
    status, details = search(heads, monotonic() + 85)
    results[status] += 1
    print("marked heads", heads, status, details, flush=True)
    if status == "HIT":
        break
print("Head-triple totals:", {k: results[k] for k in ("CLOSED","TIMEOUT","HIT")})
```
