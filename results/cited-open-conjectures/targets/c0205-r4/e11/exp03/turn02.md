```python
from pathlib import Path
import runpy

work = Path("/tmp/staggered15-7_d_8qb9")
checker = work / "certify.py"
checker.write_text(r'''
from hashlib import sha256
from pathlib import Path
from threading import Timer
from pysat.solvers import Solver
import runpy

work = Path(__file__).resolve().parent
Instance = runpy.run_path(str(work / "experiment.py"))["Instance"]

def certify(inst, tag, seconds):
    clauses = inst.cs
    dimacs = ("p cnf %d %d\n" % (inst.ids.top,len(clauses)) +
              "".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
    (work / (tag+".cnf")).write_bytes(dimacs)
    with Solver(name="g4", bootstrap_with=clauses, with_proof=True) as sol:
        timer = Timer(seconds,sol.interrupt)
        timer.start()
        try:
            ok = sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag, "result",ok,"conflicts",sol.accum_stats()["conflicts"],flush=True)
        if ok is not False:
            return ok
        proof = sol.get_proof() or []
    # Replay every addition using only Boolean unit propagation in a different
    # engine. Retaining deleted, already justified clauses is sound for RUP.
    additions = deletions = 0
    empty = False
    with Solver(name="m22",bootstrap_with=clauses) as unit:
        for i,line in enumerate(proof):
            fields = line.split()
            if not fields: continue
            if fields[0]=="d":
                deletions += 1
                continue
            c = list(map(int,fields))
            assert c.pop()==0
            status,_ = unit.propagate(assumptions=[-x for x in c])
            if status:
                print(tag,"RUP replay failed at line",i,"clause",c,flush=True)
                return "unverified"
            unit.add_clause(c)
            additions += 1
            if not c:
                empty = True
                break
        if not empty:
            status,_ = unit.propagate()
            if status:
                print(tag,"no verified terminal contradiction",flush=True)
                return "unverified"
            proof = list(proof)+["0"]
            additions += 1
    raw = ("\n".join(proof)+"\n").encode()
    (work / (tag+".drup")).write_bytes(raw)
    print(tag,"CHECKED RUP additions",additions,"ignored deletions",deletions,
          "vars",inst.ids.top,"clauses",len(clauses),
          "CNF sha256",sha256(dimacs).hexdigest(),
          "proof sha256",sha256(raw).hexdigest(),flush=True)
    return False
''')
mod = runpy.run_path(str(checker))
I,C = mod["Instance"],mod["certify"]
# First try the free tier without even invoking fragment disjointness.
free = I("free","fan",False)
r = C(free,"free-fan-no-packing",45)
if r is not False:
    C(I("free","fan",True),"free-fan-packed",30)
C(I("fixed","all",False),"fixed-all-no-packing",95)
# Does the obstruction already arise from witnesses of the fixed *private*
# arcs? Remove all terminal-arc witness activations, not the terminal arcs.
base = (work/"experiment.py").read_text()
assert base.count('if witness=="none": continue')==1
ns = {}
exec(compile(base.replace('if witness=="none": continue',
    'if witness=="private" and (u in T or v in T): continue\n'
    '            if witness=="none": continue'),"<private-witness-test>","exec"),ns)
pr = ns["Instance"]("fixed","private",False)
if C(pr,"fixed-private-witnesses",40) is True:
    pr.solve(20)
```
