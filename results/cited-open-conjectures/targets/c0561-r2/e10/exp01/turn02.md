```python
from pathlib import Path
from ast import literal_eval
from collections import Counter
from itertools import product
from math import comb, prod
import sys

work = Path("/tmp/fourblock-izcs7_xt")
sys.path.insert(0, str(work))
from search import Grid, grids, chains

parents, cases = grids()
closed, pending = literal_eval((work / "first.txt").read_text())
records = {c: (status, r, raw, roots, log) for c, status, r, raw, roots, log in closed}
unresolved = {}
for c in pending:
    g = Grid(c)
    status = g.solve(110)
    print("RETRY", c, status, "completed roots", g.done, "/", len(g.roots), dict(g.log), flush=True)
    if status in ("closed", "width"):
        records[c] = (status, g.r, g.raw, len(g.roots), dict(g.log))
    else:
        unresolved[c] = status

def profiles(c):
    return product(*(range(a + 1) for a in c))

rank = {}
by_sum = {}
for c in cases:
    D = (sum(c) - 3) // 2
    pts = list(profiles(c))
    r = rank[c] = sum(sum(f) == D for f in pts)
    w = sum(sum(f) == D + 1 for f in pts)
    counts = []
    for i, j, k, l in [(0,1,2,3), (0,2,1,3), (0,3,1,2)]:
        C, E = chains(c[i], c[j]), chains(c[k], c[l])
        for a,b,decomp in [(c[i],c[j],C), (c[k],c[l],E)]:
            flat = [f for chain in decomp for f in chain]
            assert len(flat) == len(set(flat)) == (a+1)*(b+1)
            for chain in decomp:
                assert sum(chain[0])+sum(chain[-1]) == a+b
                assert all((u[0]-v[0],u[1]-v[1]) in [(1,0),(0,1)] for v,u in zip(chain,chain[1:]))
        width = refs = roots = 0
        for A,B in product(C,E):
            m = min(len(A),len(B))
            ref = sum(sum(x)+sum(y)==D for x,y in product(A,B))
            gap = int(abs(len(A)-len(B))==1)
            assert m-ref == gap
            width += m
            refs += ref
            roots += gap*max(len(A),len(B))
        assert (refs,width)==(r,w)
        counts.append(roots)
    if c not in records:
        continue
    status, recorded_r, raw, roots, log = records[c]
    assert recorded_r==r and raw==min(counts)
    h = by_sum.setdefault(sum(c),Counter())
    h[status] += 1
    h.update(raw=raw, roots=roots, nodes=log.get("nodes",0),
             branch=log.get("branch",0), forced=log.get("forced_probe",0))
    if c in parents:
        print("PARENT",c,"r,w",r,w,"raw,roots,nodes",raw,roots,log.get("nodes",0))

print("BY SUM", {s:dict(h) for s,h in sorted(by_sum.items())})
print("TOTAL",dict(sum(by_sum.values(),Counter())),"unresolved",unresolved)

for m in parents:
    upper = 0
    used = set()
    for s in product(*(range(a//2+1) for a in m)):
        c = tuple(sorted(a-2*b for a,b in zip(m,s)))
        used.add(c)
        assert 6-sum(s)==(sum(c)-3)//2
        coeff = prod(comb(a,b)-(comb(a,b-1) if b else 0) for a,b in zip(m,s))
        upper += coeff*rank[c]
    layer = sum(prod(comb(a,x) for a,x in zip(m,f)) for f in profiles(m) if sum(f)==6)
    assert upper == layer == comb(15,6)
    print("WEIGHTED",m,upper,"all needed grids closed",used<=records.keys())
```
