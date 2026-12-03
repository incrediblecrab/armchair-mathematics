```python
from functools import cache
from importlib.util import find_spec
from ctypes.util import find_library

@cache
def moment(n):
    p = [1]
    for h in range(1, n + 1):
        j = n + 1 - h
        p = [h*x + j*y for x, y in zip(p + [0], [0] + p)]
    return p

def product(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x*y
    return r

def cofactor(u, v, i, j):
    p = product(moment(u+i), moment(v+j))
    q = product(moment(u+j), moment(v+i))
    return [x-y for x, y in zip(p, q)]

rows = []
for v in range(1, 65):
    for u in range(v):
        A, B, C = (cofactor(u, v, i, j) for i, j in ((0,1), (0,2), (1,2)))
        assert min(A) > 0 and min(C) > 0
        den = [x+y for x, y in zip(A+[0], [0]+A)]
        assert len(den) == len(B) == u+v+3
        ceilings = [-(-x//y) for x, y in zip(B, den)]
        Q = max(ceilings)
        count = max(0, Q-v-3)
        positions = count*(u+2*v+5) + count*(count-1)//2
        rows.append((u, v, Q, count, positions, ceilings[len(B)//2] == Q))

print("pairs, finite minors, finite coefficient positions, midpoint attains Q:",
      len(rows), sum(r[3] for r in rows), sum(r[4] for r in rows), sum(r[5] for r in rows))
for idx, label in ((2, "Q"), (3, "finite checks per pair")):
    lo, hi = min(r[idx] for r in rows), max(r[idx] for r in rows)
    print(label, "range", lo, hi, "first extremizers",
          next(r[:3] for r in rows if r[idx] == lo),
          next(r[:3] for r in rows if r[idx] == hi))
for v in (1, 2, 4, 8, 16, 32, 48, 64):
    print("v, Q(0,v), Q(v-1,v):", v, *(next(r[2] for r in rows if r[:2] == (u,v))
                                         for u in (0, v-1)))
print("available exact-arithmetic backends:",
      {m: find_spec(m) is not None for m in ("gmpy2", "flint")},
      {m: find_library(m) for m in ("gmp", "flint")})
```
