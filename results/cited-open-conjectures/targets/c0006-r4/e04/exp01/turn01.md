```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

N = 26
lower = 0x3b3dc7df8feffdfc3ff7ff5fff7ff0fffdfffc7fffbffffbfffd3ffffbffffc1fffffbffff8

def audit(n, mask):
    assert 0 <= mask < 1 << comb(n, 2)
    red = [[False] * n for _ in range(n)]
    for bit, (i, j) in enumerate(combinations(range(n), 2)):
        red[i][j] = bool((mask >> bit) & 1)
    cycles = sum(
        red[a][i] and red[a][b] and red[b][c] and red[c][d]
        and red[d][e] and red[e][f] and red[f][g] and red[g][h] and red[h][i]
        for a,b,c,d,e,f,g,h,i in combinations(range(n), 9)
    )
    paths = sum(not (red[a][d] or red[b][d] or red[b][c])
                for a,b,c,d in combinations(range(n), 4))
    print("audit", n, hex(mask), "red MC9", cycles, "/", comb(n, 9),
          "blue AP4", paths, "/", comb(n, 4), flush=True)
    return cycles, paths

assert audit(25, lower) == (0, 0)
E = {pair: v for v, pair in enumerate(combinations(range(N), 2), 1)}
F = [[E[a,d], E[b,d], E[b,c]] for a,b,c,d in combinations(range(N), 4)]
n_ap = len(F)
P = {(2,i,j): E[i,j] for i,j in combinations(range(N-1), 2)}
nv = len(E)

# Every actual exact-length path forces its endpoint flag. Conversely,
# setting just the actual flags true satisfies every propagation clause.
for t in range(3, 9):
    for i in range(N-1):
        for j in range(i+t-1, N-1):
            nv += 1
            P[t,i,j] = nv
            for h in range(i+t-2, j):
                F.append([-P[t-1,i,h], -E[h,j], nv])
n_ext = len(F) - n_ap
for (t,i,h), p in P.items():
    if t == 8:
        for j in range(h+1, N):
            F.append([-p, -E[i,j], -E[h,j]])

hint = [E[i,j] if (lower >> bit) & 1 else -E[i,j]
        for bit, (i,j) in enumerate(combinations(range(25), 2))]
print("unrestricted CNF:", nv, "variables;", n_ap, "AP clauses;",
      n_ext, "path extensions;", len(F)-n_ext-n_ap, "closures;",
      len(hint), "phase hints; 0 assumptions", flush=True)

with Glucose4(bootstrap_with=F, with_proof=True) as s:
    s.set_phases(hint)
    s.conf_budget(60000)
    timer = Timer(140, s.interrupt)
    timer.start()
    start = monotonic()
    try:
        ans = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    print("SAT result:", {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[ans],
          "seconds:", round(monotonic()-start, 2), s.accum_stats(), flush=True)
    model = set(s.get_model()) if ans is True else None
    proof = (s.get_proof() or []) if ans is False else None

if ans is True:
    mask = sum(1 << (v-1) for v in E.values() if v in model)
    assert audit(N, mask) == (0, 0)
elif ans is False:
    checked = 0
    empty = False
    digest = sha256()
    with Minisat22(bootstrap_with=F) as checker:
        for line in [*proof, "0"]:
            if line.startswith("d "):
                continue  # Retaining clauses is sound for RUP.
            ints = list(map(int, line.split()))
            assert ints and ints[-1] == 0
            c = ints[:-1]
            ok, _ = checker.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP addition; UNSAT not certified", checked, c)
            digest.update((line + "\n").encode())
            checked += 1
            if not c:
                empty = True
                break
            checker.add_clause(c)
    assert empty
    print("checked RUP additions through empty clause:", checked,
          "sha256:", digest.hexdigest())
```
