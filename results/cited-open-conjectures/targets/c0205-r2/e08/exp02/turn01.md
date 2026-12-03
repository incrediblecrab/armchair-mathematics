```python
from itertools import combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

start = monotonic()
V = range(15)                         # z=0, x_i=i, y_i=7+i
ALL = (1 << 15) - 1
X = range(1, 8)
rho = [0, *range(8, 15), *X]
path = [1, 2, 3, 0, 4, 5, 6, 7]
paired = [(rho[i], j) for i, j in zip(path, path[1:])]
reps = paired + [(11, 4)]
H = reps + [(rho[v], rho[u]) for u, v in paired]
assert len(set(H)) == 15
bits = [(i, j) for i in X for j in range(8) if i != j]
vid = {e: k for k, e in enumerate(bits, 1)}
colneed = np.array([5 - sum(v == j for u, v in H) for j in range(8)])
pc = np.array([i.bit_count() for i in range(256)], dtype=np.int16)
supports = list(combinations(X, 3))
deletions = [sum(1 << v for v in S) for t in range(4) for S in combinations(V, t)]
alive = ALL ^ np.array(deletions, dtype=np.int32)

# Enumerate all (A,S,B) with |S|=3. Singleton shores cannot witness
# a heavy arc: its tail has outdegree 5 and its head has indegree 5.
table = np.full(1 << 15, -1, dtype=np.int8)
for e in range(8):
    table[1 << e] = e
parts = []
for S in deletions:
    if S.bit_count() != 3:
        continue
    rem = ALL ^ S
    a = np.array([0], dtype=np.int32)
    for v in V:
        if rem >> v & 1:
            a = np.concatenate((a, a | (1 << v)))
    a = a[[2 <= int(m).bit_count() <= 10 for m in a]]
    b = rem ^ a
    cross = np.zeros(len(a), dtype=np.int32)
    for e, (u, v) in enumerate(H):
        cross |= (((a >> u) & (b >> v) & 1) << e)
    g = table[cross]
    keep = g >= 0
    parts.append((a[keep], b[keep], g[keep]))
a, b, groups = [np.concatenate(t) for t in zip(*parts)]
del parts
ax = (a >> 1) & 127
by = (b >> 8) & 127
forbid = np.empty((len(a), 7), dtype=np.uint8)
for i in X:
    # One bit controls x_i -> c_j AND rho(c_j) -> y_i.
    m = np.where(a & (1 << i), b & 255, 0)
    m |= np.where(b & (1 << (7+i)), (a & 1) | ((a >> 7) & 254), 0)
    forbid[:, i-1] = m & (255 ^ (1 << i))
keep = (pc[forbid] <= 4).all(axis=1)
ax, by, groups, forbid = (t[keep] for t in (ax, by, groups, forbid))
del a, b
avail = np.zeros((len(ax), 8), dtype=np.uint8)
for i, j in bits:
    avail[:, j] |= (((forbid[:, i-1] >> j) & 1) ^ 1) << (i-1)
keep = (pc[avail] >= colneed).all(axis=1)
ax, by, groups, forbid, avail = (t[keep] for t in (ax, by, groups, forbid, avail))
packed = np.zeros(len(ax), dtype=np.uint64)
for i in X:
    packed |= forbid[:, i-1].astype(np.uint64) << (8*(i-1))

# Exact flow feasibility of a cut for each support. For every row
# subset T, its demand must fit sum_j min(colneed_j, allowed(T,j)).
supportmask = [sum(1 << (i-1) for i in s) for s in supports]
feasible = np.ones((len(ax), len(supports)), dtype=bool)
for T in range(1, 128):
    cap = np.minimum(pc[avail & T], colneed).sum(axis=1)
    demand = np.array([4*T.bit_count() - (T & m).bit_count() for m in supportmask])
    feasible &= cap[:, None] >= demand

cases = []
for si, s in enumerate(supports):
    for swap in [(), *combinations(s, 2)]:
        pi = {i: i for i in s}
        if swap:
            i, j = swap
            pi[i], pi[j] = j, i
        F = [(i, 7+pi[i]) for i in s]
        ok = feasible[:, si].copy()
        for i, v in F:
            ok &= ((ax >> (i-1)) & (by >> (v-8)) & 1) == 0
        choices = [tuple(map(int, np.unique(packed[ok & (groups == g)]))) for g in range(8)]
        cases.append((s, swap, F, choices))
assert len(cases) == 140
upper = [sum(bool(c) for c in case[3]) for case in cases]
print("Individual degree-feasible witness orbits per case:", sorted(Counter(upper).items()),
      "max cut choices per orbit:", max(len(c) for case in cases for c in case[3]), flush=True)

def atmost(xs, k):
    return [[-v for v in t] for t in combinations(xs, k+1)]

def atleast(xs, k):
    return [list(t) for t in combinations(xs, len(xs)-k+1)] if k else []

def build(case, target):
    s, _, _, choices = case
    cnf = []
    def exact(xs, d):
        cnf.extend(atleast(xs, d))
        cnf.extend(atmost(xs, d))
    for i in X:
        exact([vid[i,j] for j in range(8) if j != i], 4 - (i in s))
    for j in range(8):
        exact([vid[i,j] for i in X if i != j], int(colneed[j]))
    n = 57
    rowlit, cutlit = {}, {}
    for g, opts in enumerate(choices, 50):
        clause = [-g]
        for m in opts:
            if m not in cutlit:
                n += 1
                w = cutlit[m] = n
                for i in X:
                    f = (m >> (8*(i-1))) & 255
                    if not f:
                        continue
                    if (i,f) not in rowlit:
                        absent = [-vid[i,j] for j in range(8) if f >> j & 1]
                        if len(absent) == 1:
                            rowlit[i,f] = absent[0]
                        else:
                            n += 1
                            rowlit[i,f] = n
                            cnf.extend([[-n, lit] for lit in absent])
                    cnf.append([-w, rowlit[i,f]])
            clause.append(cutlit[m])
        cnf.append(clause)
    cnf.extend(atleast(list(range(50,58)), target))
    return Minisat22(bootstrap_with=cnf)

def reach(rows, roots):
    lut = []
    for lo, hi in [(0,8), (8,15)]:
        t = np.zeros(1 << (hi-lo), dtype=np.int32)
        for v in range(lo, hi):
            d = 1 << (v-lo)
            t[d:2*d] = t[:d] | rows[v]
        lut.append(t)
    seen = roots & alive
    while True:
        nxt = seen | ((lut[0][seen & 255] | lut[1][seen >> 8]) & alive)
        if np.array_equal(nxt, seen):
            return seen
        seen = nxt

def crosses(e, A, B):
    u, v = e
    return (A >> u) & (B >> v) & 1

cut_rounds = 0
def test(idx, target):
    global cut_rounds
    case = cases[idx]
    s, swap, F, _ = case
    with build(case, target) as solver:
        while True:
            if monotonic()-start > 278:
                return "timeout", None
            solver.conf_budget(120000)
            sat = solver.solve_limited()
            if sat is None:
                return "budget", None
            if not sat:
                return "unsat", None
            positive = set(v for v in solver.get_model() if v > 0)
            free = [e for e in bits if vid[e] in positive]
            arcs = set(H + F + free + [(rho[v],rho[u]) for u,v in free])
            out = [sum(1 << v for w,v in arcs if w == u) for u in V]
            inc = [sum(1 << u for u,w in arcs if w == v) for v in V]
            assert len(arcs) == 68 and all(u != v for u,v in arcs)
            assert all((out[v].bit_count(), inc[v].bit_count()) ==
                       ((5,5) if v == 0 else (4,5) if v <= 7 else (5,4)) for v in V)
            roots = alive & -alive
            badcuts = set()
            for rev, rows in enumerate((out, inc)):
                seen = reach(rows, roots)
                for q in np.flatnonzero(seen != alive):
                    A = int(seen[q])
                    B = int(alive[q]) ^ A
                    badcuts.add((B,A) if rev else (A,B))
            if badcuts:
                cut_rounds += 1
                clauses = set()
                for A,B in badcuts:
                    assert not any(crosses(e,A,B) for e in arcs)
                    clauses.add(tuple(vid[u,v] for u,v in bits if crosses((u,v),A,B)
                                      or crosses((rho[v],rho[u]),A,B)))
                for c in clauses:
                    solver.add_clause(list(c))
                continue

            def separator(e):
                u,v = e
                rows = out.copy()
                rows[u] ^= 1 << v
                seen = reach(rows, 1 << u)
                good = ((alive >> u) & (alive >> v) & 1) & (1 ^ ((seen >> v) & 1))
                q = np.flatnonzero(good)
                return deletions[int(q[0])] if len(q) else None

            cert = [separator(e) for e in reps]
            score = sum(d is not None for d in cert)
            assert score >= target
            print("Strong model: case", idx, "support", s, "swap", swap, "score", score,
                  "representative S masks", cert, "free row masks",
                  [sum(1 << j for u,j in free if u == i) for i in X], flush=True)
            if score == 8:
                every = [(e,separator(e)) for e in sorted(arcs)]
                assert all(d is not None for _,d in every)
                print("HIT: arc and separator-mask list", every,
                      "strong deletion checks", len(alive), flush=True)
            return "sat", score

# Get a verified lower bound first, then test global thresholds from
# above. A timed-out or conflict-limited query is never counted UNSAT.
order = sorted(range(140), key=lambda i: (-upper[i], sum(map(len,cases[i][3]))))
best = -1
for i in order:
    status, score = test(i, 0)
    if status == "sat":
        best = score
        break
    if status == "timeout":
        break
ub = upper.copy()
for target in range(max(ub), best, -1):
    if target <= best or monotonic()-start > 278:
        break
    counts = Counter()
    unresolved = []
    for i in order:
        if ub[i] < target:
            continue
        status, score = test(i, target)
        counts[status] += 1
        if status == "unsat":
            ub[i] = target-1
        elif status == "sat":
            best = max(best,score)
            break
        else:
            unresolved.append(i)
            if status == "timeout":
                break
    print("threshold", target, dict(counts), "unresolved attempted cases", unresolved,
          "seconds", round(monotonic()-start,1), flush=True)
print("Verified best", best, "global upper bound", max(ub), "case upper histogram",
      sorted(Counter(ub).items()), "lazy connectivity rounds", cut_rounds, flush=True)
```
