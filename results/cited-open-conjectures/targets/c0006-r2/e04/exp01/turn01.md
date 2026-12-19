```python
from itertools import combinations
from collections import Counter
from math import comb
from pathlib import Path
import hashlib
import tempfile

rows = [int(s, 16) for s in (
    "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 "
    "ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0"
).split()] + [0]
V = range(24)
assert len(rows) == 24 and all(x < 1 << (23-i) for i, x in enumerate(rows))
red = [[i < j and bool(rows[i] & (1 << (j-i-1))) for j in V] for i in V]

cycles = sum(red[a][b] and red[b][c] and red[c][d] and red[a][d]
             for a,b,c,d in combinations(V, 4))
paths = [(a,b,c,d,e,f,g) for a,b,c,d,e,f,g in combinations(V, 7)
         if not (red[a][g] or red[b][g] or red[b][f] or
                 red[c][f] or red[c][e] or red[d][e])]
print("Parent: red MC4 =", cycles, "blue AP7 =", len(paths), flush=True)
assert cycles == 0

hits = [0]*24
for t, vertices in enumerate(paths):
    for v in vertices:
        hits[v] |= 1 << t
hist = Counter()
best = len(paths)+1
for D in combinations(V, 4):
    a,b,c,d = D
    survivors = len(paths) - (hits[a] | hits[b] | hits[c] | hits[d]).bit_count()
    hist[survivors] += 1
    if survivors < best:
        best, bestD = survivors, D
assert sum(hist.values()) == comb(24,4)
assert sum(k*v for k,v in hist.items()) == len(paths)*comb(17,4)
keep = [v for v in V if v not in bestD]
print("Deletions tested =", sum(hist.values()), "successful =", hist[0],
      "min/max surviving AP7 =", (best, max(hist)), "minimizers =", hist[best],
      "first minimizing deletion (1-based) =", [v+1 for v in bestD], flush=True)

W = range(20)
pairs = list(combinations(W, 2))
seed = [sum(int(red[keep[i]][keep[j]]) << (j-i-1) for j in range(i+1,20))
        for i in W]

def verify(masks):
    import numpy as np
    A = np.zeros((20,20), dtype=np.int64)
    for i,j in pairs:
        A[i,j] = (masks[i] >> (j-i-1)) & 1
    red_count = int((A * (A @ A @ A)).sum())
    blue_count = 0
    for s in combinations(W, 7):
        walk = [s[t] for t in (0,6,1,5,2,4,3)]
        blue_count += all(not A[min(u,v),max(u,v)] for u,v in zip(walk,walk[1:]))
    return red_count, blue_count

assert verify(seed) == (0,best)
if best == 0:
    print("Avoiding restriction masks (hex):", " ".join(f"{r:x}" for r in seed[:-1]))
    print("Independent counts: red MC4 = 0; blue AP7 = 0")
else:
    from pysat.solvers import Glucose4
    ids = {p:t for t,p in enumerate(pairs,1)}
    clauses = [[-ids[a,b],-ids[b,c],-ids[c,d],-ids[a,d]]
               for a,b,c,d in combinations(W,4)]
    assert len(clauses) == 4845
    clauses.extend([ids[a,g],ids[b,g],ids[b,f],ids[c,f],ids[c,e],ids[d,e]]
                   for a,b,c,d,e,f,g in combinations(W,7))
    assert len(ids) == 190 and len(clauses) == 4845 + 77520
    work = Path(tempfile.mkdtemp(prefix="mc4-ap7-n20-"))
    cnf = work / "original.cnf"
    with cnf.open("w", encoding="ascii") as f:
        f.write(f"p cnf 190 {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str,cl)) + " 0\n")
    phases = [t if red[keep[i]][keep[j]] else -t for (i,j),t in ids.items()]
    (work / "phases.txt").write_text(" ".join(map(str,phases)), encoding="ascii")
    print("Unrestricted CNF:", cnf, "SHA256:", hashlib.sha256(cnf.read_bytes()).hexdigest(),
          flush=True)
    with Glucose4(bootstrap_with=clauses, with_proof=True) as solver:
        solver.set_phases(phases)
        solver.conf_budget(100000)
        result = solver.solve_limited()
        print("SAT result (None = budget exhausted):", result, solver.accum_stats(), flush=True)
        if result is True:
            positive = {x for x in solver.get_model() if x > 0}
            masks = [sum((1 << (j-i-1)) for j in range(i+1,20) if ids[i,j] in positive)
                     for i in W]
            counts = verify(masks)
            assert counts == (0,0)
            text = " ".join(f"{r:x}" for r in masks[:-1])
            (work / "witness.hex").write_text(text+"\n", encoding="ascii")
            print("Avoiding colouring masks (hex):", text)
            print("Independent counts (red MC4, blue AP7):", counts)
        elif result is False:
            proof = work / "original.drat"
            with proof.open("w", encoding="ascii") as f:
                for line in solver.get_proof():
                    f.write(line+"\n")
            with proof.open("rb") as f:
                print("Proof for independent check:", proof, "SHA256:",
                      hashlib.file_digest(f, "sha256").hexdigest())
```
