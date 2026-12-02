```python
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from time import monotonic
from shutil import which
import gzip
import runpy
from pysat.solvers import Glucose4

root = Path("/tmp/mc5-ap7-aalg0g7k")
exp = runpy.run_path(str(root / "experiment.py"))
print("Proof-checking tools:", {x: which(x) for x in ("drat-trim", "gratgen", "c++")}, flush=True)

for sizes in [(8, 10, 9), (10, 8, 9), (9, 9, 9)]:
    tag = "-".join(map(str, sizes))
    F, nv, perimeters = exp["build"](sizes)
    cnf = root / (tag + ".cnf")
    with cnf.open("wb") as out:
        out.write(f"p cnf {nv} {len(F)}\n".encode())
        out.writelines(map(exp["line"], F))
    print(tag, "variables", nv, "clauses", len(F), "red perimeters", perimeters,
          "CNF SHA256", sha256(cnf.read_bytes()).hexdigest(), flush=True)

    proof = root / (tag + ".proof.gz")
    if sizes == (9, 9, 9):
        print("Previous UNSAT run; retained proof bytes:", proof.stat().st_size, flush=True)
        continue

    start = monotonic()
    with Glucose4(bootstrap_with=F, with_proof=True) as solver:
        sat = solver.solve()
        print(tag, "SAT" if sat else "UNSAT", solver.accum_stats(),
              "solve seconds", round(monotonic() - start, 2), flush=True)
        if not sat:
            with gzip.open(proof, "wt", compresslevel=1) as out:
                for step in solver.get_proof():
                    out.write(step + "\n")
            print("Saved proof, not yet checked:", proof, proof.stat().st_size, flush=True)
            continue
        model = {lit for lit in solver.get_model() if lit > 0}

    pairs = list(combinations(range(27), 2))
    bits = "".join("1" if exp["E"][p] in model else "0" for p in pairs)
    print(tag, "lexicographic bits (1=red):", bits, flush=True)
    red = {p for p, bit in zip(pairs, bits, strict=True) if bit == "1"}
    nr = nb = n5 = n7 = 0
    for a,b,c,d,e in combinations(range(27), 5):
        n5 += 1
        nr += all(p in red for p in ((a,b),(b,c),(c,d),(d,e),(a,e)))
    for a,b,c,d,e,f,g in combinations(range(27), 7):
        n7 += 1
        nb += all(p not in red for p in ((a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    print("Independent enumeration: red", nr, "/", n5, "blue", nb, "/", n7, flush=True)
    assert (nr, n5, nb, n7) == (0, 80730, 0, 888030)
```
