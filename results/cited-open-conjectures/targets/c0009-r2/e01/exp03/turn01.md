```python
from itertools import combinations, islice
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
import shutil
import subprocess
import numpy as np
from pysat.solvers import Cadical195

def instance(n):
    edges = list(combinations(range(n), 2))
    E = {e: k for k, e in enumerate(edges, 1)}  # positive = red
    V = {}
    clauses = []
    for i, j in edges:
        for side in (0, 1):  # 0 starts i->j; 1 starts j->i
            prev = E[i, j]
            for t in range(3, min(8, j-i+1) + 1):
                v = V[i, j, side, t] = len(E) + len(V) + 1
                clauses.append([-v, prev])  # rank >= t implies rank >= t-1
                prev = v

    for i, k, j in combinations(range(n), 3):
        for side, u, v in ((0, k, j), (1, i, k)):
            for t in range(2, min(8, v-u+1) + 1):
                inner = E[u, v] if t == 2 else V[u, v, 1-side, t]
                c = [-E[i, j], -inner]
                if t < 8:
                    c.append(V[i, j, side, t+1])
                clauses.append(c)

    for i, j, k, l in combinations(range(n), 4):
        clauses.append([E[i,j], E[j,k], E[k,l], E[i,l]])
    return E, V, clauses

def verify(n, red):
    M = np.zeros((n, n), dtype=bool)
    for i, j in red:
        M[i,j] = M[j,i] = True
    p = np.array([0,8,1,7,2,6,3,5,4])
    counts = [0, 0]
    subsets = combinations(range(n), 9)
    while batch := list(islice(subsets, 32768)):
        s = np.asarray(batch, dtype=np.intp)
        for k, q in enumerate((p, 8-p)):
            counts[k] += int(M[s[:, q[:-1]], s[:, q[1:]]].all(axis=1).sum())
    blue4 = sum(1 for i,j,k,l in combinations(range(n),4)
                if not (M[i,j] or M[j,k] or M[k,l] or M[i,l]))
    print("direct counts (red identity, red reflection, blue cycle):",
          (*counts, blue4), flush=True)
    assert (*counts, blue4) == (0, 0, 0)

def run(n, seconds, seed=None):
    E, V, cnf = instance(n)
    # Phases influence branching only; there are no assumptions or fixed edges.
    cuts = ((n+2)//3, (2*n+2)//3)
    def block(i):
        return sum(i >= c for c in cuts)
    guess = {e for e in E if block(e[0]) == block(e[1])}
    if seed is not None:
        guess = {e for e in guess if e[1] == n-1} | seed
    ranks = {}
    for d in range(1, n):
        for i in range(n-d):
            j = i+d
            if (i,j) in guess:
                ranks[i,j,0] = 1+max((ranks.get((k,j,1),1) for k in range(i+1,j)), default=1)
                ranks[i,j,1] = 1+max((ranks.get((i,k,0),1) for k in range(i+1,j)), default=1)
    phases = [v if e in guess else -v for e,v in E.items()]
    phases.extend(v if ranks.get((i,j,s),0) >= t else -v
                  for (i,j,s,t),v in V.items())
    print(f"K{n}: {len(E)} edge variables, {len(V)} rank bits, {len(cnf)} clauses",
          flush=True)
    start = monotonic()
    with Cadical195(bootstrap_with=cnf, with_proof=True) as sol:
        sol.set_phases(phases)
        answer = None
        while answer is None and monotonic()-start < seconds:
            sol.conf_budget(6000)
            answer = sol.solve_limited()
        print("status:", {True:"SAT", False:"UNSAT", None:"budget exhausted"}[answer],
              "seconds:", round(monotonic()-start, 1), sol.accum_stats(), flush=True)
        if answer is True:
            positive = set(sol.get_model())
            red = {e for e,v in E.items() if v in positive}
            print("red upper-triangle row masks (bit j means vertex j):",
                  [hex(sum(1 << j for j in range(i+1,n) if (i,j) in red))
                   for i in range(n)], flush=True)
            verify(n, red)
            return red
        if answer is False:
            folder = Path(mkdtemp(prefix=f"ref94-K{n}-"))
            formula, proof = folder/"formula.cnf", folder/"proof.drat"
            with formula.open("w") as f:
                print("p cnf", len(E)+len(V), len(cnf), file=f)
                for c in cnf:
                    print(*c, 0, file=f)
            lines = sol.get_proof()
            with proof.open("w") as f:
                for line in lines:
                    print(line, file=f)
            print("proof files:", folder, "proof lines:", len(lines), flush=True)
            checker = shutil.which("drat-trim")
            if checker:
                try:
                    r = subprocess.run([checker,str(formula),str(proof)],
                                       capture_output=True, timeout=15)
                    print("checker:", r.returncode, r.stdout[-500:].decode(errors="replace"))
                except subprocess.TimeoutExpired:
                    print("proof check timed out")
            else:
                print("proof generated, not yet independently checked")
    return None

seed26 = run(26, 40)
run(27, 204, seed26)
```
