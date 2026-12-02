```python
from pathlib import Path
from time import monotonic
import importlib.util
import shutil

work = Path("/tmp/mader13-47hoj97m")
print("retained directory:", work.is_dir(), flush=True)
if work.is_dir():
    from pysat.formula import CNF
    spec = importlib.util.spec_from_file_location("experiment", work / "experiment.py")
    ex = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ex)
    pats = list(ex.patterns())
    start = monotonic()
    for i in [0, 1, 2, 3, 4, 5, 6]:
        f = work / f"p{i}.drup"
        print(f"P{i} proof bytes:", f.stat().st_size if f.exists() else None, flush=True)
    print("native proof checkers:", {s: shutil.which(s) for s in ("drat-trim", "gratgen", "idrup-check")}, flush=True)

    ex.run(2, pats[2], work, seconds=100)

    # Check smaller outstanding proofs first. Read the actual saved DIMACS,
    # not a newly generated in-memory formula.
    proofs = sorted(
        ((work / f"p{i}.drup").stat().st_size, i)
        for i in (1, 2, 3, 4, 5, 6) if (work / f"p{i}.drup").exists()
    )
    for size, i in proofs:
        end = min(start + 282, monotonic() + 55)
        if end - monotonic() < 5:
            break
        cnf = CNF(from_file=str(work / f"p{i}.cnf"))
        proof = (work / f"p{i}.drup").read_text().splitlines()
        tick = monotonic()
        result = ex.rupcheck(cnf.clauses, proof, end)
        print(f"P{i} {result}; bytes={size} check_seconds={monotonic()-tick:.1f}", flush=True)
        if result.startswith("CHECKED UNSAT"):
            (work / f"p{i}.checked").write_text(result + "\n")
        del cnf, proof
```
