```python
from pathlib import Path
from itertools import combinations
from math import comb
from time import monotonic
from pysat.solvers import Solver
import runpy

work = Path("/tmp/mc5-ap6-ranks-heovg0da")
lib = runpy.run_path(str(work / "search.py"))
certificate, rup = lib["certificate"], lib["rup"]

# Necessary condition for rank h: the h vertices of a longest red path
# themselves avoid both targets with every consecutive edge forced red.
# UNSAT at m therefore rules out every h >= m, without fixing any of the
# path's positions among the 23 vertices.
def backbone(m):
    E = {ij:t for t,ij in enumerate(combinations(range(m),2),1)}
    C = [[E[i,i+1]] for i in range(m-1)]
    C += [[-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[a,e]]
          for a,b,c,d,e in combinations(range(m),5)]
    C += [[E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]]
          for a,b,c,d,e,f in combinations(range(m),6)]
    return C,E

for m in range(6,20):
    C,E = backbone(m)
    t = monotonic()
    with Solver(name="g4", bootstrap_with=C, with_proof=True) as s:
        s.conf_budget(180000)
        ans = s.solve_limited()
        if ans is True:
            pos = set(s.get_model())
            mask = sum(1<<i for i,v in enumerate(E.values()) if v in pos)
            red,blue,ranks = certificate(m,mask)
            assert red == blue == 0 and ranks == list(range(1,m+1))
            print("backbone SAT",m,hex(mask),
                  f"MC5 {red}/{comb(m,5)} AP6 {blue}/{comb(m,6)}",flush=True)
        elif ans is False:
            proof = s.get_proof() or []
            ok,steps = rup(C,proof)
            print("backbone UNSAT",m,"clauses",len(C),"RUP",ok,"additions",steps,
                  "rules out h >= "+str(m) if ok else "not certified",flush=True)
            if ok:
                import gzip
                (work/f"backbone{m}.drup.gz").write_bytes(
                    gzip.compress(("\n".join(proof)+"\n").encode()))
                break
        else:
            print("backbone UNKNOWN",m,"conflicts",s.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-t,2),flush=True)
```
