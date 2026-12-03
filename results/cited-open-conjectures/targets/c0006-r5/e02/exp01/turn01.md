```python
from itertools import combinations
from threading import Timer
from time import monotonic
import random

import numpy as np
from pysat.solvers import Glucose4

start = monotonic()
rng = random.Random(613)
flips = {
    1: (25, 26), 2: (7, 8), 3: (8,), 4: (6, 7, 8, 25, 26),
    5: (6, 7, 8, 9, 25, 26), 21: (25, 27), 22: (25, 26, 27),
    23: (25, 26),
}
old = np.triu(np.ones((27, 27), dtype=np.int64), 5)
for i, js in flips.items():
    for j in js:
        old[i-1, j-1] ^= 1

def enumerate_patterns(r):
    n = len(r)
    red = {(i, j) for i, j in combinations(range(n), 2) if r[i, j]}
    mc = ap = total = 0
    for a, b, c, d, e, f in combinations(range(n), 6):
        total += 1
        mc += all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        ap += all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    return total, mc, ap

# Faster exact counts for ranking phase hints. Every edge remains flippable.
upper = np.triu(np.ones((28, 28), dtype=np.int64), 1)
def score(r):
    r2 = r @ r
    mc = int(((r2 @ r2 @ r) * r).sum())
    blue = upper - r
    p = blue
    for _ in range(2):
        p = blue * (p.cumsum(axis=1) - p)
        p = blue * (p[::-1].cumsum(axis=0)[::-1] - p)
    return mc, int(p.sum())

print("27-vertex check (sextuples, red MC6, blue AP6):",
      enumerate_patterns(old), flush=True)
edges = list(combinations(range(28), 2))

def duplicate(v, mutual):
    ix = list(range(27))
    ix.insert(v, v)
    r = old[np.ix_(ix, ix)].copy()
    r[v, v+1] = mutual
    return r

seeds = []
for v in range(27):
    for mutual in (0, 1):
        r = duplicate(v, mutual)
        mc, ap = score(r)
        seeds.append((mc + ap, mc, ap, v, mutual))
seeds.sort()
print("best raw duplications (total, MC, AP, old vertex 1-based, mutual red):",
      [(s,m,a,v+1,h) for s,m,a,v,h in seeds[:6]], flush=True)

best, _, _, bv, bh = seeds[0]
phase = duplicate(bv, bh)
# Short tabu walks choose phases only; no units or assumptions enter the SAT run.
for _, _, _, v, h in seeds[:10]:
    if not best or monotonic() - start > 20:
        break
    r = duplicate(v, h)
    tabu = {}
    for step in range(18):
        if not best or monotonic() - start > 20:
            break
        moves = []
        low = 10**9
        for i,j in edges:
            r[i,j] ^= 1
            val = sum(score(r))
            r[i,j] ^= 1
            if tabu.get((i,j), -1) > step and val >= best:
                continue
            if val < low:
                low, moves = val, []
            if val == low:
                moves.append((i,j))
        i,j = rng.choice(moves)
        r[i,j] ^= 1
        tabu[i,j] = step + rng.randrange(3, 10)
        if low < best:
            best, phase, bv, bh = low, r.copy(), v, h

base = duplicate(bv, bh)
check = enumerate_patterns(phase)
assert check[0] == 376740 and check[1:] == score(phase)
print("SAT phase: duplicate old vertex", bv+1, "mutual red", bh,
      "then flip", [(i+1,j+1) for i,j in edges if base[i,j] != phase[i,j]],
      "independent counts", check, flush=True)

ids = [[0]*28 for _ in range(28)]
for x,(i,j) in enumerate(edges, 1):
    ids[i][j] = x
def clauses():
    for a,b,c,d,e,f in combinations(range(28), 6):
        yield [-ids[a][b], -ids[b][c], -ids[c][d], -ids[d][e], -ids[e][f], -ids[a][f]]
        yield [ids[a][f], ids[b][f], ids[b][e], ids[c][e], ids[c][d]]

with Glucose4(with_proof=True) as solver:
    inserted = 0
    for clause in clauses():
        solver.add_clause(clause)
        inserted += 1
    assert inserted == 753480 and solver.nof_vars() == 378
    solver.set_phases([ids[i][j] if phase[i,j] else -ids[i][j] for i,j in edges])
    print("unrestricted SAT: variables", solver.nof_vars(), "clauses", inserted,
          "fixed edges 0", flush=True)
    timer = Timer(max(1, 252 - (monotonic() - start)), solver.interrupt)
    timer.daemon = True
    timer.start()
    try:
        ans = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("result", ans, "stats", solver.accum_stats(), flush=True)
    if ans is True or best == 0:
        if ans is True:
            positive = {x for x in solver.get_model() if x > 0}
            r = np.zeros_like(phase)
            for i,j in edges:
                r[i,j] = ids[i][j] in positive
        else:
            r = phase
        counts = enumerate_patterns(r)
        assert counts == (376740, 0, 0)
        print("RED =", [(i+1,j+1) for i,j in edges if r[i,j]])
        print("certificate (sextuples, red MC6, blue AP6):", counts)
    elif ans is False:
        proof = solver.get_proof()
        print("UNSAT proof lines:", len(proof), flush=True)
        # Glucose emits DRUP. Keeping deleted clauses is sound for RUP replay.
        from pysat.solvers import Minisat22
        with Minisat22(bootstrap_with=clauses()) as verifier:
            verified = False
            additions = 0
            for line in proof:
                if monotonic() - start > 285:
                    break
                if line.startswith("d "):
                    continue
                row = list(map(int, line.split()))
                assert row and row[-1] == 0
                clause = row[:-1]
                consistent, _ = verifier.propagate(assumptions=[-x for x in clause])
                if consistent:
                    print("RUP check failed at addition", additions+1)
                    break
                additions += 1
                if not clause:
                    verified = True
                    break
                verifier.add_clause(clause)
            print("RUP additions checked", additions, "empty clause verified", verified)
    else:
        print("Timeout: unrestricted feasibility remains undecided.")
```
