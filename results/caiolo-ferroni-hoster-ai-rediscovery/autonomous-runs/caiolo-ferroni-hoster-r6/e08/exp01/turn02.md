```python
from pathlib import Path
from fractions import Fraction
from itertools import groupby
from time import monotonic
import json
import tempfile

path = Path("fiber73_e5r3bcbh/experiment.py")
ns = {}
exec(compile(path.read_text(), str(path), "exec"), ns)
sp = ns["sp"]
ds = [20, 24, 28, 29, 32, 33, 40, 41]
js = list(range(5))
start = monotonic()
polys = ns["polynomials"](ds, js)
assert len(polys) == 40
controls = {(20,2):1321722842108, (20,4):1326890627952,
            (24,2):1236088201319, (24,4):1243885589593}
z = sp.Symbol("z")
scale = 10**12
records = {}
with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, prefix="exact_", suffix=".jsonl",
                                 delete=False) as f:
    print("Exact coefficients, magnitude brackets and indexed ratios:", f.name, flush=True)
    for d in ds:
        rows, intervals = {}, {}
        print("d =", d, flush=True)
        for j in js:
            g = polys[d,j]
            st = ns["sturm"](g)
            rec = {"d":d, "j":j, "gamma":g, "sturm":list(map(int,st))}
            print("  j, Gamma(0)>0, Sturm:", j, g[0]>0, st, flush=True)
            if st[0] == st[1] == st[2]-st[3] and g[0] > 0:
                p = sp.Poly.from_list([(-1)**i*g[i] for i in reversed(range(len(g)))],
                                      z, domain=sp.ZZ).primitive()[1]
                for prec in (20,32,48,72):
                    roots = p.intervals(eps=sp.Rational(1,10**prec), inf=0)
                    assert len(roots) == st[0] and all(m == 1 for I,m in roots)
                    I = [(Fraction(a), Fraction(b)) for (a,b),m in roots]
                    assert I[0][0] > 0 and all(b<c for (_,b),(c,_) in zip(I,I[1:]))
                    L = [(scale*c)//b for (_,b),(c,_) in zip(I,I[1:])]
                    U = [(scale*e)//a for (a,_),(_,e) in zip(I,I[1:])]
                    if L == U:
                        break
                else:
                    raise ArithmeticError(("unresolved ratio",d,j))
                rows[j], intervals[j] = L, I
                rec.update(brackets=[[str(a),str(b)] for a,b in I], ratio_floors=L)
                if (d,j) in controls:
                    assert min(L) == controls[d,j]
            else:
                print("  FLAG RECHECK REQUIRED, gamma ascending:", g, flush=True)
            f.write(json.dumps(rec)+"\n")
            f.flush()
        if len(rows) != len(js):
            continue
        print("  closest (index from |root|=0, floor at 10^12):",
              [(L.index(min(L))+1,min(L)) for L in rows.values()])
        print("  second indexed ratio floors:", [rows[j][1] for j in js])
        signatures = []
        for v in zip(*rows.values()):
            signatures.append("".join("<" if a<b else ">" if a>b else "?"
                                      for a,b in zip(v,v[1:])))
        print("  indexed gap trends j=0..4, (signature, consecutive indices):",
              [(s,[i for i,_ in block]) for s,block in groupby(enumerate(signatures,1),
                                                                key=lambda x:x[1])])
        nodes = []
        for i in range(len(rows[0])):
            lo = max(I[i][1] for I in intervals.values())
            hi = min(I[i+1][0] for I in intervals.values())
            if lo >= hi:
                nodes.append(None)
                continue
            for b in range(1,100001):
                t = Fraction((lo*b)//1+1,b)
                if t < hi:
                    nodes.append(t)
                    break
            else:
                nodes.append((lo+hi)/2)
        print("  common positive separators for Gamma(-z):", ",".join(map(str,nodes)), flush=True)
        if all(t is not None for t in nodes):
            for j in js:
                g = polys[d,j]
                for i,t in enumerate(nodes,1):
                    a,b = t.as_integer_ratio()
                    value = sum(c*(-a)**n*b**(len(g)-1-n) for n,c in enumerate(g))
                    assert (-1)**i*value > 0
print("seconds:", round(monotonic()-start,2), flush=True)
```
