```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import hashlib, shutil, subprocess
from pysat.solvers import Solver

start = monotonic()
out = Path(mkdtemp(prefix="ref94-"))
print("artifact directory:", out, flush=True)

def encode(n):
    edges = list(combinations(range(n), 2))
    red = {e: u for u, e in enumerate(edges, 1)}
    clauses = []
    top = len(red)
    rank = {}
    phases = []
    for (i, j), r in red.items():
        # Phase hints only: the initial red graph has all gaps <= 7.
        phases.append(r if j-i <= 7 else -r)
        for side in (0, 1):  # 0: low first; 1: high first
            rank[i, j, side, 2] = r
            for t in range(3, min(8, j-i+1)+1):
                top += 1
                rank[i, j, side, t] = top
                clauses.append([-top, rank[i, j, side, t-1]])
                phases.append(top if j-i <= 7 else -top)
    chains = len(clauses)
    for i, k, j in combinations(range(n), 3):
        for p, q, side in ((k, j, 0), (i, k, 1)):
            for t in range(2, min(8, q-p+1)+1):
                # child>=t implies child red, by its threshold chain.
                clause = [-red[i, j], -rank[p, q, 1-side, t]]
                if t < 8:
                    clause.append(rank[i, j, side, t+1])
                clauses.append(clause)
    extensions = len(clauses) - chains
    for i, j, k, l in combinations(range(n), 4):
        clauses.append([red[i,j], red[j,k], red[k,l], red[i,l]])
    print("K", n, "variables", top, "clauses (chain, extension, perimeter)",
          (chains, extensions, len(clauses)-chains-extensions), flush=True)
    return red, top, clauses, phases

def verify(n, reds):
    r = [[False]*n for _ in range(n)]
    for i,j in reds:
        r[i][j] = r[j][i] = True
    blue4 = sum(not (r[a][b] or r[b][c] or r[c][d] or r[a][d])
                for a,b,c,d in combinations(range(n),4))
    low = high = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        low += (r[a][i] and r[i][b] and r[b][h] and r[h][c] and
                r[c][g] and r[g][d] and r[d][f] and r[f][e])
        high += (r[i][a] and r[a][h] and r[h][b] and r[b][g] and
                 r[g][c] and r[c][f] and r[f][d] and r[d][e])
    print("K", n, "direct counts (red low-first, red high-first, blue perimeter):",
          (low, high, blue4), flush=True)
    assert (low, high, blue4) == (0,0,0)

def run(n, seconds, seed=None):
    red, top, cnf, phases = encode(n)
    if seed is not None:
        # Keep the previous coloring on the first n-1 vertices as a hint only.
        phases = [v for v in phases if abs(v) > len(red)]
        phases += [r if ((i,j) in seed if j<n-1 else j-i<=7) else -r
                   for (i,j),r in red.items()]
    with Solver(name="g4", bootstrap_with=cnf, with_proof=True) as s:
        s.set_phases(phases)
        timer = Timer(max(1, seconds), s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("K", n, "status", ans, "stats", s.accum_stats(),
              "elapsed", round(monotonic()-start,2), flush=True)
        if ans is True:
            positive = {x for x in s.get_model() if x>0}
            reds = {e for e,u in red.items() if u in positive}
            verify(n, reds)
            # Bit i of row j is 1 iff edge (i,j), i<j, is red.
            print("K", n, "red lower-triangle row masks (hex):",
                  " ".join(format(sum(1<<i for i in range(j) if (i,j) in reds),"x")
                           for j in range(n)), flush=True)
            return ans, reds
        if ans is False:
            f, p = out/f"k{n}.cnf", out/f"k{n}.drat"
            with f.open("w") as w:
                print("p cnf", top, len(cnf), file=w)
                for c in cnf:
                    print(*c, 0, file=w)
            proof = s.get_proof()
            with p.open("w") as w:
                for line in proof:
                    print(line, file=w)
            print("proof lines", len(proof), "CNF sha256", hashlib.sha256(f.read_bytes()).hexdigest(),
                  "DRAT sha256", hashlib.file_digest(p.open("rb"), "sha256").hexdigest(), flush=True)
            checker = shutil.which("drat-trim")
            if checker:
                try:
                    v = subprocess.run([checker,str(f),str(p)], capture_output=True,
                                       timeout=max(1, 275-(monotonic()-start)))
                    print("checker exit", v.returncode, "tail", v.stdout[-800:], flush=True)
                except subprocess.TimeoutExpired:
                    print("proof checker timed out; UNSAT not yet certified", flush=True)
            else:
                print("proof retained; no drat-trim executable found", flush=True)
        return ans, None

ans, seed = run(27, 207)
remaining = 278 - (monotonic()-start)
if remaining > 3:
    if ans is True:
        run(28, remaining-2, seed)
    else:
        run(26, remaining-2)
```
