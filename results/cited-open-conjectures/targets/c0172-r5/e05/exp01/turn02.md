```python
from itertools import product, combinations
from functools import lru_cache
import json, tempfile

# Explicit tile convention for this experiment, not an identification inferred
# from the names V33 and H0. Boundary order is P,L,Q,R. A mark inserts a
# degree-three vertex into a triangle, retaining the triangle's three edges.
P,Q,L,R = range(4)

def tile(axis, digits):
    edges = {(P,L),(P,R),(Q,L),(Q,R)}
    n = 4
    if axis != "gap":
        a,b,u,v = (L,R,P,Q) if axis == "V" else (P,Q,L,R)
        path = [a] + list(range(n,n+len(digits)-1)) + [b]
        n += len(digits)-1
        for x,y,d in zip(path,path[1:],digits):
            for j,z in enumerate((u,v)):
                tri = (x,y,z)
                edges.update(tuple(sorted(e)) for e in combinations(tri,2))
                if d & (1<<j):
                    edges.update((w,n) for w in tri)
                    n += 1
    N = [set() for _ in range(n)]
    for x,y in edges:
        N[x].add(y)
        N[y].add(x)
    return N

def raw_relation(N,q):
    rows = set()
    for free in product(range(4),repeat=len(N)-2):
        c = (0,q)+free
        def mask(v):
            m = 0
            for w in N[v]:
                m |= 1<<c[w]
            return m
        if all(mask(v).bit_count() >= min(3,len(N[v])) for v in range(4,len(N))):
            rows.add((c[L],c[R],mask(L),mask(R),mask(P),mask(Q)))
    return sorted(rows)

specs = [("gap",())]+[(a,d) for a in ("V","H") for k in (1,2)
                      for d in product(range(4),repeat=k)]
data = {}
for a,d in specs:
    name = a+''.join(map(str,d))
    N = tile(a,d)
    data[name] = dict(N=[sorted(x) for x in N],
                      rows=[raw_relation(N,q) for q in (0,1)])

for name in ("gap","V0","V3","V33","H0","H00","H33"):
    print(name, "degrees", [len(s) for s in data[name]["N"]],
          "raw rows (equal,unequal)", [len(z) for z in data[name]["rows"]],
          "terminal pairs for unequal poles",
          sorted({(x,y) for x,y,*_ in data[name]["rows"][1]}))
assert {(x,y) for x,y,*_ in data["V3"]["rows"][1]} == {(2,3),(3,2)}
assert {(x,y) for x,y,*_ in data["H33"]["rows"][1]} == {(2,2),(3,3)}
print("Distinct joint raw relations of the",len(data),"named tiles:",
      len({tuple(tuple(tuple(r) for r in z) for z in v["rows"]) for v in data.values()}))
with tempfile.NamedTemporaryFile(mode="w", prefix="vh_raw_", suffix=".json",
                                 dir=".", delete=False) as f:
    json.dump(data,f,separators=(",",":"))
    print("Transfer artifact:",f.name)
```
