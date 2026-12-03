```python
from itertools import combinations
from collections import Counter, deque
from time import monotonic
import base64, zlib
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

rows = (50, 81, 137, 517, 14, 323, 294, 780, 664, 240)
E = [(i, j) for i, r in enumerate(rows) for j in range(10) if r >> j & 1]
din = Counter(j for i, j in E)
H = [e for e in E if rows[e[0]].bit_count() > 3 and din[e[1]] > 3]
F = [e for e in E if e not in H]
assert len(H) == 9 and len(F) == 26 and nx.is_tree(nx.Graph(H))
degrees = [(din[i], rows[i].bit_count()) for i in range(10)]
assert all(min(d) == 3 and max(d) > 3 for d in degrees)
print("base (in,out):", degrees, "fixed tree:", H, flush=True)

V = range(20)  # vertex (i,b) is 2*i+b
full = (1 << 20) - 1
deletions = [sum(1 << v for v in S) for k in range(3) for S in combinations(V, k)]
assert len(deletions) == 211

pool = IDPool()
sign = {e: pool.id() for e in F}
possible = []
for i, j in E:
    for t in (range(2) if (i, j) in sign else (0,)):
        lit = sign.get((i, j), 0) * (1 if t else -1)
        for b in range(2):
            possible.append((2*i+b, 2*j+(b ^ t), lit))

cnf, cuts, assumptions = [], {}, []
for i, j in H:
    P = [pool.id() for _ in V]
    S = [pool.id() for _ in V]
    cuts[i, j] = P, S
    assumptions.append(P[2*i])
    cnf.extend([[-P[2*j]], [-S[2*j]]])
    cnf.extend([[-p, -s] for p, s in zip(P, S)])
    cnf.extend(CardEnc.atmost(S, bound=2, vpool=pool, encoding=EncType.seqcounter).clauses)
    for u, v, lit in possible:
        if (u, v) != (2*i, 2*j):
            # An active arc leaving P must end in S, except the designated copy.
            cnf.append(([-lit] if lit else []) + [-P[u], P[v], S[v]])

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def reach(adj, alive, start):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def parent_tree(adj, alive):
    root = next(bits(alive))
    parent = [20]*20  # 20 marks the root and deleted vertices
    queue, seen = deque([root]), 1 << root
    while queue:
        u = queue.popleft()
        for v in bits(adj[u] & alive & ~seen):
            parent[v] = u
            queue.append(v)
            seen |= 1 << v
    assert seen == alive
    return bytes(parent)

print("SAT variables, clauses, active tail assumptions:", pool.top, len(cnf), len(assumptions), flush=True)
started = monotonic()
def solve(solver, active):
    while monotonic() - started < 250:
        solver.conf_budget(10000)
        ans = solver.solve_limited(assumptions=active)
        if ans is not None:
            return ans
    return None

models = learned = 0
failure_hist = Counter()
with Solver(name="g4", bootstrap_with=cnf) as solver:
    while True:
        ans = solve(solver, assumptions)
        if ans is not True:
            print("result:", "UNSAT" if ans is False else "TIME BUDGET, inconclusive",
                  "models:", models, "valid connectivity clauses added:", learned,
                  "histogram {failed deletion sets: models}:", sorted(failure_hist.items()), flush=True)
            if ans is False:
                core = solver.get_core() or []
                for a in list(core):
                    trial = [x for x in core if x != a]
                    if solve(solver, trial) is False:
                        core = trial
                print("already-excluding heavy requirements:", [e for e, a in zip(H, assumptions) if a in core])
            break

        models += 1
        model = set(solver.get_model())
        arcs = {(u, v) for u, v, lit in possible if not lit or lit in model}
        out, inc = [0]*20, [0]*20
        for u, v in arcs:
            out[u] |= 1 << v
            inc[v] |= 1 << u
        assert len(arcs) == 70
        assert [(inc[v].bit_count(), out[v].bit_count()) for v in V] == [degrees[v//2] for v in V]

        private = {}
        for (i, j), (p, s) in cuts.items():
            P = sum(1 << v for v in V if p[v] in model)
            S = sum(1 << v for v in V if s[v] in model)
            Q = full ^ (P | S)
            assert not P & S and S.bit_count() <= 2
            assert [(u, v) for u, v in arcs if P >> u & 1 and Q >> v & 1] == [(2*i, 2*j)]
            private[i, j] = (P, S, Q)

        new_clauses, failures = set(), 0
        for S in deletions:
            alive = full ^ S
            root = next(bits(alive))
            if reach(out, alive, root) == alive and reach(inc, alive, root) == alive:
                continue
            failures += 1
            # A smallest reachable set is a sink SCC: a nonsink reaches
            # a downstream vertex whose reachable set is strictly smaller.
            P = min((reach(out, alive, u) for u in bits(alive)), key=int.bit_count)
            Q = alive ^ P
            assert Q
            crossing = {lit for u, v, lit in possible if P >> u & 1 and Q >> v & 1}
            assert 0 not in crossing and crossing.isdisjoint(model)
            new_clauses.add(tuple(sorted(crossing)))

        if failures:
            failure_hist[failures] += 1
            for clause in sorted(new_clauses):
                solver.add_clause(list(clause))
            learned += len(new_clauses)
            if models <= 3 or models % 100 == 0:
                print("model", models, "failed deletion sets", failures, "clauses added so far", learned, flush=True)
            continue

        print("PASS; earlier failing models:", models-1, "connectivity clauses:", learned)
        print("sign-one base arcs (all others zero):", [e for e in F if sign[e] in model])
        print("lift row masks:", out)
        print("private cuts: base heavy arc -> (P,S,Q) bitmasks, sheet-0 copy:", private)
        cert = b"".join(parent_tree(adj, full ^ S) for S in deletions for adj in (out, inc))
        print("211 tree pairs; deletion sets in size then lexicographic order; forward then reverse;"
              " 20 parent bytes per tree, 20=root/deleted; zlib+base85:",
              base64.b85encode(zlib.compress(cert, 9)).decode())
        break
```
