```python
from itertools import combinations, islice
from threading import Timer
from pathlib import Path
import tempfile
import shutil
import subprocess
import time
import numpy as np
from pysat.solvers import Solver

n = 27
V = range(n)
edges = list(combinations(V, 2))
blue = {e: k for k, e in enumerate(edges, 1)}
top = len(edges)
ge = {}
cnf = []

# ge[e,d,t] means e is red and its continuation rank in direction d is >= t.
# Threshold 2 is exactly "red"; thresholds beyond the interval size are false.
for i, j in edges:
    for d in (0, 1):
        previous = -blue[i, j]
        ge[i, j, d, 2] = previous
        for t in range(3, min(8, j-i+1) + 1):
            top += 1
            ge[i, j, d, t] = top
            cnf.append([-top, previous])
            previous = top

for i, k, j in combinations(V, 3):
    for d, (u, v) in enumerate(((k, j), (i, k))):
        for t in range(2, min(8, v-u+1) + 1):
            # Inner threshold implies inner red; outer blue disables the move.
            clause = [blue[i, j], -ge[u, v, 1-d, t]]
            consequent = ge.get((i, j, d, t+1))
            if consequent is not None:
                clause.append(consequent)
            cnf.append(clause)

for i, j, k, l in combinations(V, 4):
    cnf.append([-blue[i,j], -blue[j,k], -blue[k,l], -blue[i,l]])

print("n, edge variables, total variables, base clauses:",
      n, len(edges), top, len(cnf), flush=True)

def verify(model):
    positive = set(x for x in model if x > 0)
    B = np.zeros((n, n), dtype=np.bool_)
    for e, v in blue.items():
        i, j = e
        B[i,j] = B[j,i] = v in positive
    U = np.triu(B, 1).astype(np.int64)
    cycles = int((U * (U @ U @ U)).sum())
    paths = [0, 0]
    copies = combinations(V, 9)
    order = np.array([0,8,1,7,2,6,3,5,4])
    while chunk := list(islice(copies, 32000)):
        A = np.array(chunk, dtype=np.int16)
        for d, p in enumerate((order, 8-order)):
            paths[d] += int((~B[A[:,p[:-1]], A[:,p[1:]]].any(axis=1)).sum())
    print("blue edge bits in lexicographic (i,j) order:",
          ''.join(str(int(B[i,j])) for i,j in edges), flush=True)
    print("blue edges; red identity, red reflection, blue boundary-cycle counts:",
          int(U.sum()), *paths, cycles, flush=True)
    assert paths == [0, 0] and cycles == 0

def extra_clauses(mode):
    ans = []
    for i, j in edges:
        if isinstance(mode, int):
            if j+mode >= n:
                continue
            e = (i+mode, j+mode)
        elif mode == "reflection":
            e = (n-1-j, n-1-i)
            if (i,j) >= e:
                continue
        else:
            continue
        x, y = blue[i,j], blue[e]
        ans.extend(([-x, y], [x, -y]))
    return ans

for mode, seconds in [(8, 24), (7, 18), ("reflection", 35), ("unrestricted", 185)]:
    extra = extra_clauses(mode)
    t0 = time.monotonic()
    with Solver(name="g4", bootstrap_with=cnf+extra, with_proof=True) as s:
        s.set_phases([v if i//8 != j//8 else -v for (i,j),v in blue.items()])
        timer = Timer(seconds, s.interrupt)
        timer.start()
        try:
            result = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("mode, result, conflicts, seconds:", mode, result,
              s.accum_stats()["conflicts"], round(time.monotonic()-t0, 2), flush=True)
        if result is True:
            verify(s.get_model())
            break
        if result is False and mode == "unrestricted":
            directory = Path(tempfile.mkdtemp(prefix="ramsey94-"))
            inp, proof = directory/"rank.cnf", directory/"proof.drat"
            with inp.open("w") as f:
                print("p cnf", top, len(cnf), file=f)
                for c in cnf:
                    print(*c, 0, file=f)
            with proof.open("w") as f:
                for line in s.get_proof():
                    print(line, file=f)
            print("unrestricted UNSAT proof and CNF:", directory, flush=True)
            checker = shutil.which("drat-trim")
            if checker:
                try:
                    p = subprocess.run([checker, str(inp), str(proof)],
                                       capture_output=True, timeout=16)
                    print("checker:", p.returncode, p.stdout[-500:], flush=True)
                except subprocess.TimeoutExpired:
                    print("proof check timed out; UNSAT not yet certified", flush=True)
            else:
                print("proof saved but not yet independently checked", flush=True)
```
