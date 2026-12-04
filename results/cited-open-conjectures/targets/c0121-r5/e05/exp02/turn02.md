```python
from collections import Counter
from functools import cache

seed = ((0,2),(0,3),(0,4),(4,6),(0,6),(0,7),(0,8),(0,9))
zero = (0,)*8
one = {zero: 1}
unit = [tuple(int(i == j) for i in range(8)) for j in range(8)]

def mul(P,Q):
    out = Counter()
    for u,a in P.items():
        for v,b in Q.items():
            out[tuple(i+j for i,j in zip(u,v))] += a*b
    return out

def edge(i,j):
    return diagonal(*sorted((i,j)))

@cache
def diagonal(i,j):
    if j == i+1 or (i,j) == (0,10):
        return one
    if (i,j) in seed:
        return {unit[seed.index((i,j))]: 1}
    for t,(u,v) in enumerate(seed):
        if i < u < j < v or u < i < v < j:
            num = mul(edge(i,u),edge(j,v)) + mul(edge(i,v),edge(j,u))
            return {k[:t]+(k[t]-1,)+k[t+1:]: a for k,a in num.items()}
    raise AssertionError((i,j))

# In the flipped chart the odd fan coordinates and y have weight one.
# Check homogeneity directly on every Ptolemy term, without fan fibers.
def weight(k):
    return k[0]+k[2]+k[3]+k[4]+k[6]

arcs = ((1,9),(2,8),(3,5),(5,7))
factors = [edge(*s) for s in arcs]
for s,F,expected in zip(arcs,factors,(-1,1,-1,-1)):
    weights = {weight(k) for k in F}
    assert weights == {expected}
    print(s, "terms",len(F),"weight",expected,
          "y exponents",sorted({k[3] for k in F}))

P = one
for F in factors:
    P = mul(P,mul(F,F))
rows = {}
layers = Counter()
for k,v in P.items():
    beta = k[:3]+k[4:]
    assert beta not in rows
    assert weight(k) == -4
    rows[beta] = (k[3],v)
    layers[k[3]] += 1
print("(2,2,2,2): complete y slices",len(rows),
      "singleton counts by y exponent", sorted(layers.items()))
for q in (-1,0,1):
    v,beta = max((v,beta) for beta,(s,v) in rows.items() if s==q)
    print("q",q,"beta",beta,"three entries",
          tuple(v if s==q else 0 for s in (-1,0,1)))
```
