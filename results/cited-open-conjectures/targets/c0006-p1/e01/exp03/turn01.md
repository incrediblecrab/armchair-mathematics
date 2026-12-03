```python
from itertools import combinations
from threading import Timer
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver
import hashlib, shutil

def certify(n, red):
    # A strictly upper triangular adjacency matrix counts increasing paths only.
    import numpy as np
    A = np.zeros((n, n), dtype=np.int64)
    for i, j in red:
        A[i, j] = 1
    paths = np.linalg.matrix_power(A, 8)
    ap = sum((a,e) not in red and (b,e) not in red and
             (b,d) not in red and (c,d) not in red
             for a,b,c,d,e in combinations(range(n), 5))
    return int(paths.sum()), int((paths * A).sum()), ap

n = 33
edges = list(combinations(range(n), 2))
blocks32 = {(i,j) for i,j in combinations(range(32), 2) if i//4 != j//4}
print("32-vertex blocks (red MP9, red MC9, blue AP5):", certify(32, blocks32), flush=True)

# The phase hint is not an assumption: every one of the 528 edges is free.
hint = {(i,j) for i,j in edges if 4 <= j-i < 32}
print("33-vertex phase hint, same counts:", certify(n, hint), flush=True)
pool, cnf, phases = IDPool(), CNF(), []
def var(key, preferred):
    v = pool.id(key)
    phases.append(v if preferred else -v)
    return v

R = {ij:var(('R', *ij), ij in hint) for ij in edges}
P = dict(R)
reachable = set(hint)
for r in range(2, 9):
    Q, nxt = {}, set()
    for i,j in edges:
        if j-i < r:
            continue
        mids = range(i+r-1, j)
        yes = any((i,t) in reachable and (t,j) in hint for t in mids)
        q = Q[i,j] = var(('P',r,i,j), yes)
        if yes:
            nxt.add((i,j))
        for t in mids:
            cnf.append([-P[i,t], -R[t,j], q])
    P, reachable = Q, nxt
for ij,p in P.items():
    cnf.append([-p,-R[ij]])

# L[t,j]: a blue ij exists with i <= t; S[t,j]: one exists with t <= i < j.
L, S = {}, {}
for j in range(1,n):
    for t in range(j):
        v = L[t,j] = var(('L',t,j), any((i,j) not in hint for i in range(t+1)))
        cnf.append([R[t,j], v])
        if t:
            cnf.append([-L[t-1,j], v])
    for t in reversed(range(j)):
        v = S[t,j] = var(('S',t,j), any((i,j) not in hint for i in range(t,j)))
        cnf.append([R[t,j], v])
        if t+1 < j:
            cnf.append([-S[t+1,j], v])
for b,d,e in combinations(range(n), 3):
    if b and b+1 < d:
        cnf.append([R[b,d], R[b,e], -S[b+1,d], -L[b-1,e]])

print("unrestricted CNF:", pool.top, "variables,", len(cnf.clauses), "clauses", flush=True)
print("drat-trim:", shutil.which("drat-trim"), flush=True)
with Solver(name='g4', bootstrap_with=cnf.clauses, with_proof=True) as s:
    s.set_phases(phases)
    timer = Timer(180, s.interrupt)
    start = monotonic()
    timer.start()
    try:
        answer = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("answer:", answer, "seconds:", round(monotonic()-start,2), "stats:", s.accum_stats(), flush=True)
    if answer is True:
        pos = set(s.get_model())
        red = {ij for ij in edges if R[ij] in pos}
        counts = certify(n, red)
        assert counts[1:] == (0,0)
        print("verified counts (MP9, MC9, AP5):", counts)
        print("blue neighbors j>i, rows i=1,...,32, one-based:",
              [[j+1 for j in range(i+1,n) if (i,j) not in red] for i in range(n-1)])
    elif answer is False:
        out = Path(mkdtemp(prefix="mc9-ap5-"))
        cnf.to_file(str(out / "instance.cnf"))
        proof = s.get_proof()
        with (out / "proof.drat").open("w") as f:
            for line in proof:
                print(line, file=f)
        print("UNCHECKED proof:", out, len(proof), "lines", flush=True)
        for file in sorted(out.iterdir()):
            with file.open("rb") as f:
                print(file.name, hashlib.file_digest(f,"sha256").hexdigest())
        if shutil.which("drat-trim"):
            import subprocess
            run = subprocess.run(["drat-trim", str(out/"instance.cnf"), str(out/"proof.drat")],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=85)
            print("checker:", run.returncode, run.stdout[-1200:].decode(errors="replace"))
```
