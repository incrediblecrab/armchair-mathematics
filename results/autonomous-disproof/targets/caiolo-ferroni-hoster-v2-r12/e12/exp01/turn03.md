```python
from pathlib import Path
from collections import Counter
import os
import signal
import stat
import sympy as sp

work = Path("/tmp/dual-chow-ir5_3v0f")
st = work.lstat()
assert stat.S_ISDIR(st.st_mode) and st.st_uid == os.getuid() and not (st.st_mode & 0o077)
path = work / "experiment.py"
ns = {}
exec(compile(path.read_bytes(), str(path), "exec"), ns)

# Completed incidence inversions from runs 1 and 2, in descending Q order.
coeff = {
    (2,2,7): (1109052,28496355,61707643,8971895),
    (2,3,7): (175809774,5328899642,13595731076,2331666354),
    (2,3,8): (382394292,14554006649,51295790004,21665550543),
    (3,2,7): (56690019,1796924208,4857266461,898665216),
    (3,2,8): (111864654,4659946087,17997136416,8227449263),
    (2,4,7): (16834974975,566091702525,1620865964306,320915993657),
    (2,4,8): (134668000530,6356930641972,27319038582884,13612584822440),
    (2,4,9): (327182810220,17788386953691,93714424988025,77609667898694,6347861903353),
    (3,3,7): (6000573012,211293489116,628237854328,128845609372),
    (3,3,8): (43498816893,2228070884723,10231266729030,5439683571763),
    (3,3,9): (101167851330,6102911345415,34727434381365,30494681160004,2541401349983),
}
original = ns["certificate"]
def record(r, flags):
    g = original(r, flags)
    coeff[4,2,r] = tuple(g)
    return g
ns["certificate"] = record

class Budget(Exception):
    pass
def stop(*unused):
    raise Budget
signal.signal(signal.SIGALRM, stop)
signal.alarm(280)
try:
    ns["run"](4, 2, str(work))
except Budget:
    print("A further (4,2) batch is checkpointed; no conclusion for its unfinished ranks.", flush=True)
finally:
    signal.alarm(0)

y = sp.Symbol("y")
cuts = {7: (-5,-1), 8: (-9,-2), 9: (-20,-3,-sp.Rational(1,2))}
summary = Counter()
isolators = {}
for key, g in sorted(coeff.items()):
    p,s,r = key
    q = sp.Poly.from_list(g, y, domain=sp.QQ)
    sf = q.sqf_part()
    zero = int(sf.eval(0) == 0)
    seq = (sf.exquo(sp.Poly(y,y,domain=sp.QQ)) if zero else sf).sturm()
    def variations(at):
        v = [sp.sign(z.LC()) * (-1)**z.degree() if at == -sp.oo
             else sp.sign(z.LC()) if at == sp.oo else sp.sign(z.eval(at)) for z in seq]
        v = [z for z in v if z]
        return sum(a != b for a,b in zip(v,v[1:]))
    a,b,c = map(variations, (-sp.oo,0,sp.oo))
    signs = (int(sp.sign(q.LC()))*(-1)**q.degree(),
             *(int(sp.sign(q.eval(t))) for t in (*cuts[r],0)))
    summary[r,sf.degree(),(a-b,zero,b-c),signs] += 1
    if a-b == sf.degree() == q.degree():
        isolators[key] = [ab for ab,m in q.intervals(eps=sp.Rational(1,10**7))]
    else:
        print("Exceptional root count:", key, g, (a-b,zero,b-c), flush=True)

print("Summary (rank, squarefree degree, distinct (-,0,+), signs at -inf/cuts/0):",
      dict(sorted(summary.items())), flush=True)
motion = Counter()
for (p,s,r), U in sorted(isolators.items()):
    for (pp,ss,rr), V in sorted(isolators.items()):
        if rr == r and pp+ss == p+s and pp > p:
            order = tuple("left" if v[1]<u[0] else "right" if u[1]<v[0] else "unresolved"
                          for u,v in zip(U,V))
            motion.update(order)
            print("Fixed total, ordered roots:", (p,s,r), "to", (pp,ss,rr), order)
print("Root comparisons:", dict(motion))
for key in ((2,4,9),(3,3,9),(4,2,9)):
    if key in isolators:
        print("Rank-nine outer root enclosures:", key, isolators[key][0], isolators[key][-1])

if len(coeff) == 14:
    for name in ("counts-2-2.pkl","counts-3-3.pkl","counts-4-2.pkl","experiment.py"):
        (work / name).unlink(missing_ok=True)
    if not any(work.iterdir()):
        work.rmdir()
```
