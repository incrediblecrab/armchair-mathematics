```python
from pathlib import Path
from collections import Counter
from hashlib import sha256
from time import monotonic
import importlib.util
from pysat.solvers import Solver as Sat, Minisat22

path = Path("/tmp/terminal13_774oxdfb/engine.py")
spec = importlib.util.spec_from_file_location("terminal13_engine", path)
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

# Check every UNSAT result with a different solver used only for unit
# propagation. Ignoring proof deletions is sound for RUP. A final empty
# clause must check even if the original solver detected UNSAT on input.
active = {}
class Traced:
    def __init__(self, *, name, bootstrap_with, with_proof):
        self.cnf = [tuple(c) for c in bootstrap_with]
        self.db = Sat(name=name, bootstrap_with=self.cnf, with_proof=True)
        active["last"] = self
    def __enter__(self): return self
    def __exit__(self, *exc): self.db.delete()
    def __getattr__(self, name): return getattr(self.db, name)
    def add_clause(self, c):
        self.cnf.append(tuple(c))
        return self.db.add_clause(c)

g.Solver = Traced
def rup(cnf, proof, digest):
    n = 0
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in list(proof) + ["0"]:
            if line.startswith("d "): continue
            c = list(map(int, line.split()))
            assert c.pop() == 0
            ok, _ = ck.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP clause", c)
            digest.update((" ".join(map(str,c))+" 0\n").encode())
            ck.add_clause(c)
            n += 1
            if not c: break
    return n

# No private vertices high in both directions can be missed here.
# Writing r for their number and f for the number of unported private
# heavy trees, h=10+r-f. If I,O count real arcs into/out of terminals,
# high-head/high-tail degree sums give
# h >= max(p+4r+ell+I, q+4r+ell+O), I,O>=3.
profiles = [(p,q,r) for p in range(11) for q in range(11) for r in range(11)
            if p+q+r==10 and p<=q and max(p,q)+3*r<=7]
print("degree-feasible (p,q,r) up to reversal", profiles, flush=True)

# Deliberately disable the leaf, subtree and root budget filters. This
# eliminates dependence of the final coverage on their sharper arguments.
g.budget = lambda *args: True
cs = list(g.cases(False))
inventory = Counter(k[:3] for k,F in cs)
print("unpruned flexible inventory", len(cs), sorted(inventory.items()), flush=True)
digest = sha256()
stats = Counter()
unknown = []
start = monotonic()
done = 0
for j,(k,F) in enumerate(cs):
    if monotonic()-start > 235: break
    status, lazy, data = g.solve(k[0], F, k[2], False, limit=50000, proof=True)
    stats[k[:3],status] += 1
    if status == "CANDIDATE":
        print(status,k,F,data,flush=True)
        break
    if status == "UNKNOWN":
        unknown.append(j)
    else:
        cnf = active["last"].cnf
        digest.update(repr((k,F,cnf)).encode())
        stats["RUP additions"] += rup(cnf,data,digest)
        stats["lazy cuts"] += lazy
    done = j+1
print("completed prefix",done,"of",len(cs),"seconds",round(monotonic()-start,2),
      "unknown indices",unknown,flush=True)
print("outcomes",sorted((str(k),v) for k,v in stats.items()),flush=True)
print("checked stream",digest.hexdigest(),flush=True)
```
