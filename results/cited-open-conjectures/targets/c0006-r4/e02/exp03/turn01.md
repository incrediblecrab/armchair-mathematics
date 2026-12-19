```python
from itertools import combinations, count
from math import comb
from threading import Timer
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
n = 25
V = range(1, n + 1)
edges = list(combinations(V, 2))
ids = count(1)
B = {e: next(ids) for e in edges}  # Positive means blue.
F = []
hint = {B[i, j]: j - i <= 2 for i, j in edges}

def value(lit):
    return hint[abs(lit)] == (lit > 0)

def prefix_or(x, y):
    if x is None:
        return y
    z = next(ids)
    F.extend(([-x, z], [-y, z], [x, y, -z]))
    hint[z] = value(x) or value(y)
    return z

R, L = {}, {}
for i in V:
    p = None
    for j in range(i + 1, n + 1):
        R[i, j] = p
        if j < n:
            p = prefix_or(p, B[i, j])
for j in V:
    p = None
    for i in range(1, j):
        L[i, j] = p
        if i < j - 1:
            p = prefix_or(p, B[i, j])
for e in edges:
    if R[e] is not None and L[e] is not None:
        F.append([-B[e], -R[e], -L[e]])

# Real paths force P[t,i,j]. Conversely, assigning exactly the real
# paths to P satisfies every propagation clause, so no colouring is lost.
P = {(1, i, j): -B[i, j] for i, j in edges}
for t in range(2, 9):
    for i, j in edges:
        if j - i < t:
            continue
        z = P[t, i, j] = next(ids)
        reachable = False
        for a in sorted({1, t // 2, t - 1}):
            for h in range(i + a, j - (t - a) + 1):
                x, y = P[a, i, h], P[t - a, h, j]
                F.append([-x, -y, z])
                reachable |= value(x) and value(y)
        hint[z] = reachable
        if t == 8:
            F.append([-z, B[i, j]])

nv = max(hint)
assert len(hint) == nv and all(len(c) >= 2 for c in F)
print("unrestricted CNF:", nv, "variables,", len(F), "clauses", flush=True)

def direct_counts(blue):
    red = [[False] * (n + 1) for _ in range(n + 1)]
    for i, j in edges:
        red[i][j] = (i, j) not in blue
    mc = sum(red[a][i] and red[a][b] and red[b][c] and red[c][d]
             and red[d][e] and red[e][f] and red[f][g] and red[g][h]
             and red[h][i]
             for a, b, c, d, e, f, g, h, i in combinations(V, 9))
    ap = sum(not (red[a][d] or red[b][d] or red[b][c])
             for a, b, c, d in combinations(V, 4))
    return mc, ap

square = {e for e in edges if e[1] - e[0] <= 2}
reg = [direct_counts(square), direct_counts(square | {(1, 25)})]
assert reg == [(1, 0), (0, 1)]
print("direct regression counts (MC9, AP4):", reg, flush=True)

with Solver(name="g4", bootstrap_with=F, with_proof=True) as s:
    # Nonbinding initial phases only; no assumptions or fixed edge colours.
    s.set_phases([z if v else -z for z, v in hint.items()])
    timer = Timer(140, s.interrupt)
    timer.start()
    try:
        ans = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("SAT status:", ans, "stats:", s.accum_stats(), flush=True)
    if ans is True:
        positive = set(s.get_model())
        assert all(any(l in positive for l in c) for c in F)
        blue = {e for e in edges if B[e] in positive}
        mask = sum(1 << t for t, e in enumerate(edges) if e not in blue)
        print("red mask, lex pairs from bit 0:", hex(mask))
        print("blue edges (all others red):", sorted(blue))
        counts = direct_counts(blue)
        print("direct counts:", counts, "out of", (comb(n, 9), comb(n, 4)))
        assert counts == (0, 0)
    elif ans is False:
        proof = s.get_proof()
        out = Path(mkdtemp(prefix="mc9-ap4-25-", dir="."))
        cnf = out / "instance.cnf"
        drup = out / "proof.drat"
        cnf.write_text(f"p cnf {nv} {len(F)}\n" +
                       "".join(" ".join(map(str, c)) + " 0\n" for c in F))
        drup.write_text("\n".join(proof) + "\n")
        for p in (cnf, drup):
            print(p, "sha256", sha256(p.read_bytes()).hexdigest(), flush=True)
        # Recheck each addition by unit propagation alone. Keeping deleted
        # clauses is sound because all retained additions have been verified.
        checked = 0
        empty = False
        with Solver(name="m22", bootstrap_with=F) as checker:
            for line in proof:
                if line.startswith("d "):
                    continue
                if monotonic() - start > 275:
                    print("proof check incomplete: time budget")
                    break
                nums = list(map(int, line.split()))
                assert nums and nums[-1] == 0 and 0 not in nums[:-1]
                clause = nums[:-1]
                ok, _ = checker.propagate(assumptions=[-l for l in clause])
                if ok:
                    print("addition not verified by RUP:", checked + 1, clause)
                    break
                checked += 1
                if not clause:
                    empty = True
                    break
                checker.add_clause(clause)
        print("RUP additions checked:", checked, "verified empty clause:", empty)
```
