```python
from pathlib import Path
import json, marshal
from math import comb
from types import FunctionType

work = Path("/tmp/g24-schur-10faztzm")
exec(marshal.loads((work / "engine.marshal").read_bytes()))
data = [json.loads(line) for line in (work / "results.jsonl").read_text().splitlines()]
assert {(z["a"], z["B"], tuple(z["L"])) for z in data} == set(jobs())
assert len(data) == len(jobs()) and all("closure" in z and "status" not in z for z in data)
null = lambda z: z["n"] - z["R"]
for a in range(5):
    zz = [z for z in data if z["a"] == a]
    byB = [sum(null(z) for z in zz if z["B"] == B) for B in range(7)]
    one = [sum(null(z) for z in zz if z["B"] == B and not z["L"][1]) for B in range(7)]
    assert one == [1,3,5,6,5,3,1]
    print("a, tested, nonzero, sums of Schur multiplicities by B:", a, len(zz),
          sum(null(z)>0 for z in zz), byB)
priority = [z for z in data if 0 < z["a"] < 4 and z["L"][0] >= 6]
print("priority blocks, nonzero, summed nullity:", len(priority),
      sum(null(z)>0 for z in priority), sum(map(null, priority)))
print("mixed B=6 survivors:", [(z["a"], z["L"], z["R"], z["n"], z["pivot"], z["closure"])
      for z in priority if z["B"] == 6 and null(z)])
def schurdim(L, ell):
    if any(L[ell:]): return 0
    v = (tuple(L) + (0,)*ell)[:ell]
    return prod(Fraction(v[i]-v[j]+j-i,j-i) for j in range(ell) for i in range(j))
print("whole module dimensions, ell=1,2,3,4:",
      [int(sum(comb(4,z["a"])*null(z)*schurdim(z["L"],ell) for z in data)) for ell in range(1,5)],
      flush=True)

# Independent two-row check: apply (1.4) directly to divided monomials,
# without tableaux, in the four swap eigenspaces of parity (0,0,1,1).
@lru_cache(None)
def four(d):
    return tuple((i,j,k,d-i-j-k) for i in range(d+1)
                 for j in range(d-i+1) for k in range(d-i-j+1))
def canon(z, signs):
    z = list(z)
    s = 1
    for i,chi in zip((0,2),signs):
        if z[i] == z[i+1] and chi == -1: return None,0
        if z[i] > z[i+1]:
            z[i],z[i+1] = z[i+1],z[i]
            s *= chi
    return tuple(z),s
@lru_cache(None)
def monbasis(d,e,signs):
    basis = []
    for x in four(d):
        for y in four(e):
            z = tuple(zip(x,y))
            if tuple((i+j)%2 for i,j in z) != (0,0,1,1): continue
            if canon(z,signs)[0] == z: basis.append(z)
    return tuple(basis)
def direct(degree,signs):
    d,e = degree
    index = {z:i for i,z in enumerate(monbasis(d,e,signs))}
    rows = []
    for dx in range(d+1):
        for dy in range(e+1):
            if not dx+dy or (dx+dy)%2: continue
            for z in monbasis(d-dx,e-dy,signs):
                a,c = Counter(),Counter()
                for j,(x,y) in enumerate(z):
                    u,s = canon(z[:j]+((x+dx,y+dy),)+z[j+1:],signs)
                    if s:
                        a[index[u]] += s
                        c[index[u]] += s*(x+y)
                A,C = ({i:v for i,v in w.items() if v} for w in (a,c))
                if A or C: rows.append((A,C))
    return len(index),rows
directcheck = FunctionType(check.__code__, dict(check.__globals__, matrix=direct))
for b in (5,6):
    results = [directcheck((b,b),signs) for signs in product((1,-1),repeat=2)]
    assert all("closure" in z for z in results)
    predicted = sum(null(z) for z in data if z["a"]==2 and sum(z["L"])==2*b
                    and not z["L"][2] and z["L"][1]<=b)
    assert sum(map(null,results)) == predicted
    print("direct (b,b), b =", b, "(rank,columns,pivot mod 1009,lift closure) ++,+-,-+,--:",
          [(z["R"],z["n"],z["pivot"],z["closure"]) for z in results], flush=True)
```
