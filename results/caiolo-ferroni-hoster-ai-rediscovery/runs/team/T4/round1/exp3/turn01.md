```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

x = sp.Symbol("x")
legs = (3, 12, 48, 192)
forbidden = {a | b for a, b in combinations(legs, 2)} - {48 | 192}
rv = np.array([min(4, j.bit_count()) - int(j in forbidden) for j in range(256)])
coloops = np.array([sum(1 << i for i in range(8)
                        if j & (1 << i) and rv[j] > rv[j ^ (1 << i)])
                    for j in range(256)])

def compute(p, s, a, b):
    order = [p-1, s-1] + [i for i in range(8) if i not in (p-1, s-1)]
    m = (a, b) + (1,)*6
    shape = tuple(t+1 for t in m)
    v = np.indices(shape, dtype=np.int16)
    size = v.sum(axis=0)
    support = sum((v[i] < m[i]) * (1 << j) for i, j in enumerate(order))
    single = sum((v[i] == m[i]-1) * (1 << j) for i, j in enumerate(order))
    rank = size - 4 + rv[support]
    r = int(rank[m])
    flat = np.ones(shape, dtype=bool)
    circuit = (size == rank + 1)
    for i in range(8):
        lo = (slice(None),)*i + (slice(None, -1),)
        hi = (slice(None),)*i + (slice(1, None),)
        flat[lo] &= rank[hi] > rank[lo]
        circuit[hi] &= rank[lo] == size[lo]
    assert np.array_equal(flat, (single & coloops[support]) == 0)
    weight = (np.array([comb(a,i) for i in range(a+1)])[v[0]] *
              np.array([comb(b,i) for i in range(b+1)])[v[1]])
    assert int(weight[circuit].sum()) == 41
    n4 = int(weight[circuit & (size == 4)].sum())
    girth = int(size[circuit].min())

    ids = [np.flatnonzero(flat & (rank == k)) for k in range(r+1)]
    F = np.zeros((rank.size, r+1), dtype=object)
    F[0, 0] = 1
    H = np.zeros(r+1, dtype=object)
    for k in range(r):
        Z = np.zeros((rank.size, k+1), dtype=object)
        Z[ids[k]] = F[ids[k], :k+1]
        tensor = Z.reshape(shape + (k+1,))
        # Axis-wise Pascal transforms weight each u <= v by prod binom(v_i,u_i).
        for i, t in enumerate(m):
            T = np.moveaxis(tensor, i, 0)
            for j in range(t):
                T[j+1:] = T[j+1:] + T[j:-1]
        H[r-k:] += (-1)**(r-k) * Z[-1]
        for d in range(k+1, r+1):
            vals = Z[ids[d]]
            if (d-k) % 2 == 0:
                vals = -vals
            target = F[ids[d], :d+1]
            for shift in range(d-k+1):
                target[:, shift:shift+k+1] += vals
            F[ids[d], :d+1] = target
    H += F[-1]
    assert H[-1] == 0
    h = tuple(map(int, H[:-1]))
    assert h == h[::-1] and min(h) > 0
    spanning = rank == r
    mu = int((weight * (1-2*(size % 2)))[spanning].sum())
    assert h[0] == (-1)**r * mu
    return h, n4, girth

@lru_cache(None)
def sturm(h):
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    Q = P.sqf_part()
    seq = [Q, Q.diff()]
    while seq[-1].degree() > 0:
        g = seq[-1]
        # Positive-leading divisor makes prem a positive multiple of rem.
        z = -seq[-2].prem(g if g.LC() > 0 else -g)
        assert not z.is_zero
        seq.append(z.primitive()[1])
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (Q.degree(),
            variations([(-1)**f.degree() * f.LC() for f in seq]),
            variations([f.TC() for f in seq]),
            variations([f.LC() for f in seq]))

pairs = [(1,2), (5,6), (1,3), (5,7), (1,5)]
results, signatures, failures = {}, Counter(), []
for p, s in pairs:
    for a in range(1,7):
        for b in range(1,7):
            h, n4, girth = compute(p,s,a,b)
            results[p,s,a,b] = h
            q, vm, v0, vp = sturm(h)
            signatures[len(h), q, vm, v0, vp] += 1
            if vm-v0 != q:
                failures.append((p,s,a,b,h,(q,vm,v0,vp)))
                print("HIT", failures[-1], flush=True)
            if (a,b) == (2,2):
                print("pair", (p,s), "m=(2,2): #4-circuits, girth, coefficients, Sturm:",
                      n4, girth, h, (q,vm,v0,vp), flush=True)
            if (a,b) == (6,6):
                print("pair", (p,s), "m=(6,6): #4-circuits, girth, first half coefficients, Sturm:",
                      n4, girth, h[:7], (q,vm,v0,vp), flush=True)
    if (p,s) != (1,5):
        assert all(results[p,s,a,b] == results[p,s,b,a]
                   for a in range(1,7) for b in range(1,7))
print("Unextended:", results[1,2,1,1])
print("Cases, distinct polynomials, failures:", len(results), len(set(results.values())), len(failures))
print("Counts by (rank, square-free degree, V(-inf), V(0), V(+inf)):", sorted(signatures.items()))
print("Strict coefficientwise CD > AB, CD < AB, or neither when both sizes exceed one:",
      Counter(">" if all(y > z for y,z in zip(results[5,7,a,b],results[1,3,a,b]))
              else "<" if all(y < z for y,z in zip(results[5,7,a,b],results[1,3,a,b]))
              else "neither" for a in range(2,7) for b in range(2,7)))
```
