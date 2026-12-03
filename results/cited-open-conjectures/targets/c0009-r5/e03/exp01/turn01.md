```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import shutil
import subprocess
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
w = "000000000001111111111111110000011111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000"
assert len(w) == 351 and w.count("1") == 199
old = [[0]*27 for _ in range(27)]
for (i,j), bit in zip(combinations(range(27), 2), w, strict=True):
    old[i][j] = old[j][i] = int(bit)

n = 28
pairs = list(combinations(range(n), 2))
quads = list(combinations(range(n), 4))
def blue_cycles(B):
    return sum(B[i][j] and B[j][k] and B[k][l] and B[i][l]
               for i,j,k,l in quads)

def path_counts(B):
    base = [[int(not x) for x in row] for row in B]
    levels = {2: (base, base)}
    for k in range(3,10):
        pl, pr = levels[k-1]
        left, right = ([[0]*n for _ in range(n)] for _ in range(2))
        for i,j in pairs:
            if j-i >= k-1 and not B[i][j]:
                left[i][j] = sum(pr[h][j] for h in range(i+1,j-k+3))
                right[i][j] = sum(pl[i][h] for h in range(i+k-2,j))
        levels[k] = left, right
    return levels

def direct_certificate(B):
    left = right = seen = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        seen += 1
        if not (B[a][i] or B[i][b] or B[b][h] or B[h][c] or
                B[c][g] or B[g][d] or B[d][f] or B[f][e]):
            left += 1
        if not (B[i][a] or B[a][h] or B[h][b] or B[b][g] or
                B[g][c] or B[c][f] or B[f][d] or B[d][e]):
            right += 1
    assert seen == comb(n,9) and len(quads) == comb(n,4)
    return left, right, blue_cycles(B)

# Pick a branching hint, not a restriction: duplicate each possible old
# vertex adjacently and try both colors of the edge between its twins.
best = None
for v in range(27):
    labels = list(range(v+1)) + list(range(v,27))
    for twin_blue in (0,1):
        B = [[old[x][y] if x != y else 0 for y in labels] for x in labels]
        B[v][v+1] = B[v+1][v] = twin_blue
        levels = path_counts(B)
        counts = tuple(sum(map(sum, m)) for m in levels[9]) + (blue_cycles(B),)
        key = (sum(counts), v, twin_blue)
        if best is None or key < best:
            best, seed, seed_levels, seed_counts = key, B, levels, counts
assert direct_certificate(seed) == seed_counts
print("best of 54 phase seeds: (total forbidden, duplicated old vertex, twin blue) =",
      best, "direct counts (left,right,cycle) =", seed_counts, flush=True)

edge = {ij: t for t,ij in enumerate(pairs,1)}  # positive = blue
top = len(edge)
flag = {}
clauses = []
phases = [x if seed[i][j] else -x for (i,j),x in edge.items()]
for (i,j),x in edge.items():
    flag[2,i,j,0] = flag[2,i,j,1] = -x
for k in range(3,10):
    for i,j in pairs:
        if j-i < k-1:  # no path of this order fits
            continue
        for side in (0,1):
            top += 1
            flag[k,i,j,side] = top
            phases.append(top if k < 9 and seed_levels[k][side][i][j] else -top)
            if k == 9:
                clauses.append([-top])
        for h in range(i+1,j-k+3):
            clauses.append([edge[i,j], -flag[k-1,h,j,1], flag[k,i,j,0]])
        for h in range(i+k-2,j):
            clauses.append([edge[i,j], -flag[k-1,i,h,0], flag[k,i,j,1]])
for i,j,k,l in quads:
    clauses.append([-edge[i,j],-edge[j,k],-edge[k,l],-edge[i,l]])
assert len(edge) == 378 and not any(len(c)==1 and abs(c[0])<=378 for c in clauses)
print("unrestricted CNF: variables", top, "clauses", len(clauses),
      "edge assumptions 0; Glucose4 budget 225 seconds", flush=True)

with Glucose4(bootstrap_with=clauses, with_proof=True) as s:
    s.set_phases(phases)
    alarm = Timer(225, s.interrupt)
    alarm.daemon = True
    alarm.start()
    t = monotonic()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        alarm.cancel()
        alarm.join()
    print("solver result", result, "seconds", round(monotonic()-t,2),
          "stats", s.accum_stats(), flush=True)
    if result is True:
        model = set(s.get_model())
        B = [[0]*n for _ in range(n)]
        for (i,j),x in edge.items():
            assert (x in model) != (-x in model)
            B[i][j] = B[j][i] = int(x in model)
        bits = "".join(str(B[i][j]) for i,j in pairs)
        print("SAT lex bits (1 blue):", bits, flush=True)
        counts = direct_certificate(B)
        print("blue edges", bits.count("1"), "nine-subsets", comb(n,9),
              "four-subsets", len(quads), "direct counts (left,right,cycle)", counts)
        assert counts == (0,0,0)
    elif result is None:
        print("TIMEOUT: no K28 certificate and no upper bound.")
    else:
        folder = Path(mkdtemp(prefix="palt9-cmon4-k28-"))
        cnf, proof = folder/"instance.cnf", folder/"proof.drup"
        with cnf.open("w") as f:
            print("p cnf",top,len(clauses),file=f)
            for c in clauses:
                print(*c,0,file=f)
        with proof.open("wb") as f:
            if getattr(s,"prfile",None) is not None:
                s.prfile.seek(0)
                shutil.copyfileobj(s.prfile,f)
            else:
                for line in s.get_proof():
                    f.write((line+"\n").encode())
        print("UNSAT artifacts", folder, "proof bytes", proof.stat().st_size, flush=True)
        checker = shutil.which("drat-trim")
        if checker:
            try:
                p = subprocess.run([checker,str(cnf),str(proof)],capture_output=True,
                                   timeout=max(1,280-(monotonic()-start)))
                print("checker exit",p.returncode,"output tail",p.stdout[-500:])
                assert p.returncode == 0 and b"s VERIFIED" in p.stdout
            except subprocess.TimeoutExpired:
                print("Proof retained; checking timed out. UNSAT not yet certified.")
        else:
            # Glucose emits DRUP: every addition must follow by unit
            # propagation. Ignoring deletions is sound for this check.
            verified = False
            with Minisat22(bootstrap_with=clauses) as check, proof.open() as f:
                for lineno,line in enumerate(f,1):
                    if monotonic()-start > 280:
                        print("Check timed out at line",lineno,flush=True)
                        break
                    fields = line.split()
                    if not fields or fields[0] == "d":
                        continue
                    assert fields[-1] == "0"
                    c = list(map(int,fields[:-1]))
                    ok,_ = check.propagate(assumptions=[-lit for lit in c])
                    assert not ok, ("non-RUP addition",lineno)
                    if not c:
                        verified = True
                        break
                    check.add_clause(c)
            print("independent RUP check reached verified empty clause:",verified)
```
