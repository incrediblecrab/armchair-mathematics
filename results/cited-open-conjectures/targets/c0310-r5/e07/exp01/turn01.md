```python
from itertools import combinations
from math import prod
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec

rows = range(4)
triples = list(combinations(range(33), 3))
width = 66
B = 1 << (8 * width)
H = B // 2
assert H > 6 * 36**99  # Absolute Leibniz bound for every cofactor coefficient.
offset = [H]
for d in range(1, 100):
    offset.append(B * offset[-1] + H)

def unpack(value, d):
    raw = (value + offset[d]).to_bytes(width * (d + 1), "little")
    return [int.from_bytes(raw[i:i+width], "little") - H
            for i in range(0, len(raw), width)]

m = [prod(h + (n+1-h)*B for h in range(1, n+1)) for n in range(36)]
pairs = {(u,v,a,b): m[u+a]*m[v+b] - m[u+b]*m[v+a]
         for u,v in combinations(range(32), 2)
         for a,b in combinations(rows, 2)}

stats = {key: [] for key in ("Q1", "Q3", "Z")}
controls = Counter()
mid = Counter()
nco = npos = nfinite = ncoeff = maxdegree = 0
for u,v,w in triples:
    s = u + v + w
    A = []
    for j in rows:
        a,b,c = (r for r in rows if r != j)
        value = (pairs[u,v,a,b]*m[w+c] - pairs[u,v,a,c]*m[w+b]
                 + pairs[u,v,b,c]*m[w+a])
        coeff = unpack(value, s+6-j)
        assert coeff == coeff[::-1]
        if min(coeff) <= 0:
            k = next(k for k,x in enumerate(coeff) if x <= 0)
            raise ArithmeticError(("cofactor",u,v,w,j,k,coeff[k]))
        A.append(coeff)
        nco += 1
        npos += len(coeff)
    Q = {}
    for j in (1,3):
        den = [x+y for x,y in zip(A[j]+[0], [0]+A[j])]
        assert len(den) == len(A[j-1])
        quot = [(x+y-1)//y for x,y in zip(A[j-1],den)]
        Q[j] = max(quot)
        mid[j] += (quot[(len(quot)-1)//2] == Q[j])
    Z = max(Q[1]-1, Q[3]-3)
    controls[(Q[1]-1 > Q[3]-3) - (Q[1]-1 < Q[3]-3)] += 1
    for key,val in (("Q1",Q[1]),("Q3",Q[3]),("Z",Z)):
        stats[key].append((val,(u,v,w)))
    count = max(0,Z-w)
    nfinite += count
    ncoeff += count*(s+7) + count*(w+1+Z)//2
    if count:
        maxdegree = max(maxdegree, s+6+Z)
    if (u,v,w) in ((0,1,2),(0,1,32),(30,31,32)):
        print("sample (u,v,w), Q1, Q3, Z:", (u,v,w),Q[1],Q[3],Z)
print("triples, strictly positive cofactors, cofactor positions:", len(triples),nco,npos)
for key,values in stats.items():
    print(key,"min, max (with example triples):",min(values),max(values))
print("midpoint attains ceiling, by j:",dict(mid))
print("threshold controlled by Q1 / tie / Q3:", controls[1],controls[0],controls[-1])
print("finite minors required (inclusive Z), coefficient positions, max degree:",
      nfinite,ncoeff,maxdegree)
print("available exact arithmetic:", {p:find_spec(p) is not None for p in ("gmpy2","flint")},
      "GMP library:",find_library("gmp"))
```
