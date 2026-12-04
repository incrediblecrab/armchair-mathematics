```python
from pathlib import Path
import runpy, shutil, subprocess, sys

work = Path("/tmp/reflective66-vpuww56v")
exp = runpy.run_path(str(work / "experiment.py"))
print("External proof checker:", shutil.which("drat-trim"), flush=True)

checker = r'''
import gzip, sys
from pathlib import Path
from time import monotonic
from pysat.solvers import Minisat22

def check(work, tag):
    start = monotonic()
    adds = deletions = 0
    empty = False
    with Minisat22() as s:
        with gzip.open(work/(tag+".cnf.gz"), "rt") as cnf:
            p, kind, nv, nc = cnf.readline().split()
            assert (p,kind)==("p","cnf")
            n = 0
            for line in cnf:
                c = list(map(int,line.split()))
                assert c[-1]==0 and all(0<abs(x)<=int(nv) for x in c[:-1])
                s.add_clause(c[:-1])
                n += 1
            assert n == int(nc)
        with gzip.open(work/(tag+".drup.gz"), "rt") as proof:
            for i,line in enumerate(proof,1):
                if line.startswith("d "):
                    # Keeping an already justified clause is sound for RUP.
                    deletions += 1
                    continue
                c = list(map(int,line.split()))
                assert c[-1]==0 and 0 not in c[:-1]
                c.pop()
                ok,_ = s.propagate(assumptions=[-x for x in c])
                if ok:
                    raise ValueError(f"{tag}: addition {i} is not RUP: {c}")
                s.add_clause(c)
                adds += 1
                empty |= not c
        assert empty, "no verified empty clause"
    print("RUP verified",tag,"additions",adds,"deletions ignored",deletions,
          "seconds",round(monotonic()-start,2),flush=True)
    (work/(tag+".checked")).write_text(f"{adds} {deletions}\n")

if __name__ == "__main__":
    check(Path(sys.argv[1]),sys.argv[2])
'''
(work/"check_rup.py").write_text(checker)

# Try to refute the four remaining individual branches as well. They are
# not needed for coverage: at degree 19 at most 27*19 - 506 = 7 vertices
# can have degree <19, so any eight excluded marked positions suffice.
f,deg = exp["base"](19)
for v in range(4):
    branch = exp["marked"](f,deg,19,v)
    ans = exp["run"](work,19,v,branch,30)
    if ans is True:
        break
else:
    for tag in ("d20-v6","d19-v6","d20-v0"):
        try:
            subprocess.run([sys.executable,str(work/"check_rup.py"),str(work),tag],
                           check=True,timeout=42)
        except subprocess.TimeoutExpired:
            print("RUP replay timed out:",tag,flush=True)
            break
```
