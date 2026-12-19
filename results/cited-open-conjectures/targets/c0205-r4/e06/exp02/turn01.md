```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose3, Minisat22

V = range(13)
ALL = (1 << 13) - 1
arcs = [(u, v) for u in V for v in V if 0 < abs(u - v) <= 4]
aid = {e: i for i, e in enumerate(arcs, 1)}
deletions = [sum(1 << x for x in s) for j in range(3) for s in combinations(V, j)]
assert len(arcs) == 84 and len(deletions) == 92

def exact(lits, k, guard=None):
    prefix = [] if guard is None else [-guard]
    return ([[-x for x in c] for c in combinations(lits, k + 1)] +
            [prefix + list(c) for c in combinations(lits, len(lits) - k + 1)])

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def reach(rows, root, alive):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length() - 1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def crossing(X, Y):
    return [aid[u, v] for u, v in arcs if (X >> u) & 1 and (Y >> v) & 1]

def check_rup(cnf, proof):
    # Keeping deleted clauses is sound for reverse unit propagation.
    checked = 0
    digest = sha256()
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in list(proof) + ["0"]:
            if line.startswith("d "):
                continue
            nums = list(map(int, line.split()))
            assert nums[-1] == 0
            c = nums[:-1]
            if ck.propagate(assumptions=[-x for x in c])[0]:
                return ("NOT-RUP", checked, c[:15])
            checked += 1
            digest.update((" ".join(map(str, nums)) + "\n").encode())
            if not c:
                return ("CHECKED", checked, digest.hexdigest())
            ck.add_clause(c)
    raise AssertionError("no empty clause")

def run(layout, light_count):
    start = monotonic()
    out = [3 if x == "P" else 4 for x in layout]
    inc = [3 if x == "Q" else 4 for x in layout]
    heavy = [(u, v) for u, v in arcs if out[u] == inc[v] == 4]
    light = [aid[u, v] for u, v in arcs if out[u] == inc[v] == 3]
    assert sum(out) == sum(inc) == 46
    cnf = []
    for i in V:
        cnf.extend(exact([aid[u, v] for u, v in arcs if u == i], out[i]))
        cnf.extend(exact([aid[u, v] for u, v in arcs if v == i], inc[i]))
    cnf.extend(exact(light, light_count))
    with Minisat22(bootstrap_with=cnf) as ds:
        degree_sat = ds.solve()
        forced = [e for e in heavy if not ds.solve(assumptions=[-aid[e]])] if degree_sat else []
    print("CASE", layout, light_count, "degree/light feasible:", degree_sat,
          "degree-forced heavy:", forced, flush=True)

    top = 84
    for u, v in heavy:
        a = aid[u, v]
        X, S, Y = (list(range(top + j*13 + 1, top + (j+1)*13 + 1)) for j in range(3))
        top += 39
        cnf += [[-a, X[u]], [-a, Y[v]], [-S[u]], [-S[v]]]
        for i in V:
            cnf += [[X[i], S[i], Y[i]], [-X[i], -S[i]], [-X[i], -Y[i]],
                    [-S[i], -Y[i]], [-X[i], a], [-S[i], a]]
        cnf.extend(exact([S[i] for i in V if i not in (u, v)], 2, guard=a))
        for i, j in arcs:
            if (i, j) != (u, v):
                cnf.append([-X[i], -Y[j], -aid[i, j]])

    lazy = {}
    models = 0
    with Glucose3(bootstrap_with=cnf, with_proof=True) as sat:
        while True:
            sat.conf_budget(60000)
            ans = sat.solve_limited()
            if ans is None:
                print("UNKNOWN", layout, light_count, "models", models,
                      "cuts", len(lazy), "stats", sat.accum_stats(), flush=True)
                return
            if not ans:
                proof = sat.get_proof()
                result = check_rup(cnf, proof)
                print("UNSAT", layout, light_count, "models", models,
                      "lazy (X,Y) masks", list(lazy.values()), "RUP", result,
                      "seconds", round(monotonic() - start, 2), flush=True)
                return
            models += 1
            pos = {x for x in sat.get_model() if x > 0}
            edges = [(u, v) for u, v in arcs if aid[u, v] in pos]
            rows = [sum(1 << v for u, v in edges if u == i) for i in V]
            cols = [sum(1 << u for u, v in edges if v == i) for i in V]
            assert [r.bit_count() for r in rows] == out
            assert [c.bit_count() for c in cols] == inc
            assert sum(a in pos for a in light) == light_count
            failures = {}
            for s in deletions:
                alive = ALL ^ s
                root = next(members(alive))
                f = reach(rows, root, alive)
                b = reach(cols, root, alive)
                for x, y in ((f, alive ^ f), (alive ^ b, b)):
                    if x and y:
                        clause = tuple(crossing(x, y))
                        assert not pos.intersection(clause)
                        failures[clause] = (x, y)
            if failures:
                for clause, pair in failures.items():
                    assert clause not in lazy
                    lazy[clause] = pair
                    cnf.append(list(clause))
                    sat.add_clause(list(clause))
                continue

            witnesses = []
            for u, v in edges:
                reduced = rows.copy()
                reduced[u] ^= 1 << v
                for s in deletions:
                    if s.bit_count() != 2 or s & ((1 << u) | (1 << v)):
                        continue
                    alive = ALL ^ s
                    x = reach(reduced, u, alive)
                    if not (x >> v) & 1:
                        assert pos.intersection(crossing(x, alive ^ x)) == {aid[u, v]}
                        witnesses.append((u, v, s, x))
                        break
                else:
                    raise AssertionError(("dispensable arc", u, v))
            print("CERTIFIED MODEL", layout, light_count, "outmasks", rows,
                  "deletions passed", len(deletions),
                  "(tail,head,S-mask,X-mask)", witnesses, flush=True)
            return

for layout in ("PQPQPQ" + "R" + "PQPQPQ", "PPQQPQ" + "R" + "QPPQPQ"):
    for count in (2, 3):
        run(layout, count)
```
