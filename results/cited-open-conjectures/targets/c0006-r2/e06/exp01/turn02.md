```python
from pathlib import Path
import sys, time
from itertools import combinations

work = Path("/tmp/mc4-ap8-p-if5dmcp_")
path = work/"experiment.py"
src = path.read_text()
old = """    for m in range(2,8):
        for i,j in e:"""
assert src.count(old) == 1
# Odd layers depend on (i+1,j), so increasing i silently omitted the
# skip-left alternative. Even layers depend on (i,j-1).
src = src.replace(old, """    for m in range(2,8):
        for i,j in (e if m%2==0 else reversed(e)):""")
src = src.replace("def encoding(p):", "def encoding(p, prefix_only=False):")
pos = "    def notF(i):"
assert src.count(pos) == 1
src = src.replace(pos, """    if prefix_only:
        return nv,clauses,e,D
""" + pos)
fixed = work/"experiment_fixed.py"
fixed.write_text(src)
sys.path.insert(0,str(work))
import experiment_fixed as ex
from pysat.solvers import Solver

# Independently enumerate every blue alternating subset of sizes 2..7 of
# the known parent, in the orientation appropriate to each gate layer.
r = ex.adj(ex.parent)
nv,clauses,e,D = ex.encoding(1,prefix_only=True)
expected = {}
for m in range(2,8):
    hits = set()
    for s in combinations(ex.V,m):
        walk = [s[t//2] if t%2==0 else s[-1-t//2] for t in range(m)]
        if m%2:
            walk = [s[-1-t//2] if t%2==0 else s[t//2] for t in range(m)]
        if not any(r[a][b] for a,b in zip(walk,walk[1:])):
            hits.add((s[0],s[-1]))
    for k,i,j in D:
        if k==m:
            expected[k,i,j] = (any((i,t) in hits for t in range(i+1,j+1))
                               if m%2==0 else
                               any((t,j) in hits for t in range(i,j)))
with Solver(name="m22",bootstrap_with=clauses) as s:
    assert s.solve(assumptions=[v if r[i][j] else -v for (i,j),v in e.items()])
    model = set(s.get_model())
    assert all((v in model)==expected[key] for key,v in D.items())
print("Fixed recurrence: independently matched all",len(D),"parent interval gates.",flush=True)

t0 = time.monotonic()
for p in [25,*range(24,0,-1)]:
    if time.monotonic()-t0 > 240:
        break
    if ex.branch(work,p,12000) is True:
        break
```
