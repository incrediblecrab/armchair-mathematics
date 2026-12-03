```python
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import gzip
import hashlib
import shutil
from pysat.formula import CNF
from pysat.solvers import Glucose4, Minisat22

out = Path(mkdtemp(prefix="ramsey84-", dir=".")).resolve()
print("Artifacts:", out, "external checker:", shutil.which("drat-trim"), flush=True)

n = 24
edges = list(combinations(range(n), 2))
blue = {e: k for k, e in enumerate(edges, 1)}
clauses = []
for i, j, k, l in combinations(range(n), 4):
    clauses.append([-blue[i, j], -blue[j, k], -blue[k, l], -blue[i, l]])

# T[s,i,j,h] asserts length >= h, starting at the left (s=0)
# or right (s=1) endpoint. Level 1 is true; level 8 is false.
T = {}
nv = len(edges)
for d in range(1, n):
    for i in range(n-d):
        j = i+d
        for s in (0, 1):
            carry = (i, j-1) if s == 0 else (i+1, j)
            inner = (i+1, j) if s == 0 else (i, j-1)
            for h in range(2, min(7, d+1)+1):
                nv += 1
                T[s, i, j, h] = nv
                if h > 2:
                    clauses.append([-nv, T[s, i, j, h-1]])
                if h <= d:
                    clauses.append([-T[s, *carry, h], nv])
                if h == 2:
                    clauses.append([blue[i, j], nv])
                else:
                    clauses.append([blue[i, j], -T[1-s, *inner, h-1], nv])
            if d >= 7:
                clauses.append([blue[i, j], -T[1-s, *inner, 7]])

walk = (0, 10, 1, 9, 4, 8, 6, 7)
split = [blue[tuple(sorted(e))] for e in pairwise(walk)]
CNF(from_clauses=clauses).to_file(str(out / "base.cnf"))
print("variables", nv, "base clauses", len(clauses), "split edge IDs", split, flush=True)

def certificate(model, r):
    pos = set(v for v in model if v > 0)
    mask = sum(1 << k for k in range(len(edges)) if k+1 in pos)
    print("candidate branch", r+1, "blue mask", hex(mask), flush=True)
    b = [[False]*n for _ in range(n)]
    for k, (i, j) in enumerate(edges):
        b[i][j] = b[j][i] = bool((mask >> k) & 1)
    assert all(not b[u][v] for u, v in list(pairwise(walk))[:r])
    assert b[walk[r]][walk[r+1]]
    direct = reflected = n8 = 0
    for a,c,e,g,h,f,d,z in combinations(range(n), 8):
        n8 += 1
        direct += not (b[a][z] or b[z][c] or b[c][d] or b[d][e] or
                       b[e][f] or b[f][g] or b[g][h])
        reflected += not (b[z][a] or b[a][d] or b[d][c] or b[c][f] or
                          b[f][e] or b[e][h] or b[h][g])
    n4 = cycles = 0
    for i,j,k,l in combinations(range(n), 4):
        n4 += 1
        cycles += b[i][j] and b[j][k] and b[k][l] and b[l][i]
    print("blue edges", mask.bit_count(), "8-subsets/direct/reflected", n8, direct, reflected,
          "4-subsets/perimeters", n4, cycles, flush=True)
    assert (n8, direct, reflected, n4, cycles) == (735471, 0, 0, 10626, 0)
    (out / "counterexample.txt").write_text(hex(mask) + "\n")

def replay(formula, trace):
    # Ignoring deletions is sound for RUP. Only Boolean unit propagation
    # is used; the replay solver is never asked to search.
    additions = 0
    with Minisat22() as check:
        consistent = True
        for clause in formula:
            if not check.add_clause(clause, no_return=False):
                consistent = False
                break
        for line in trace:
            tok = line.split()
            if tok[0] == "d":
                continue
            assert tok[-1] == "0"
            c = list(map(int, tok[:-1]))
            if consistent and check.propagate(assumptions=[-x for x in c])[0]:
                raise ValueError(f"non-RUP addition {additions+1}: {c}")
            additions += 1
            if not c:
                return additions
            if consistent:
                consistent = check.add_clause(c, no_return=False)
    raise ValueError("no checked empty clause")

for r in reversed(range(7)):
    units = [-x for x in split[:r]] + [split[r]]
    formula = clauses + [[v] for v in units]
    start = monotonic()
    with Glucose4(bootstrap_with=formula, with_proof=True) as sat:
        timer = Timer(23, sat.interrupt)
        timer.start()
        try:
            sat.conf_budget(75000)
            result = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("branch", r+1, "units", units, "status", result,
              "conflicts", sat.accum_stats()["conflicts"],
              "seconds", round(monotonic()-start, 2), flush=True)
        if result is True:
            certificate(sat.get_model(), r)
            break
        if result is None:
            continue
        trace = sat.get_proof()
    if not trace or trace[-1].strip() != "0":
        trace.append("0")
    raw = ("\n".join(trace) + "\n").encode("ascii")
    path = out / f"branch{r+1}.drup.gz"
    path.write_bytes(gzip.compress(raw, compresslevel=1, mtime=0))
    count = replay(formula, trace)
    print("checked branch", r+1, "RUP additions", count,
          "uncompressed SHA256", hashlib.sha256(raw).hexdigest(), flush=True)
```
