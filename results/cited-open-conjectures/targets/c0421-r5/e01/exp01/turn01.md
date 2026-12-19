```python
from fractions import Fraction
from math import comb
import numpy as np
from sympy import Poly, Symbol, isprime

X = Symbol("X")
records = []
for p in range(29, 12001, 24):
    if not isprime(p):
        continue
    m = (p - 1) // 2
    nr = np.ones(p, dtype=bool)
    t = np.arange(m + 1, dtype=np.int64)
    nr[t*t % p] = False
    c = np.flatnonzero(nr).astype(np.int64)
    assert len(c) == m

    # In the split algebra F_p[X]/(X^m+1), the gcd with a row
    # consists precisely of the linear factors at its zero coordinates.
    prev = np.ones_like(c)
    cur = prev.copy()
    early_hit = np.zeros(m, dtype=bool)
    terminal = []
    for r in range(1, m):
        u = (2*r + 1)*cur
        if r % 2:
            u *= c
        prev, cur = cur, (u - (r*r % p)*prev) % p  # cur = (r+1)! Q_{r+1}(c)
        hit = cur == 0
        if r + 1 >= m - 2:
            terminal.append(hit)
        else:
            early_hit |= hit

    a, b, e = (int(h.sum()) for h in terminal)
    residual = ~(terminal[0] | terminal[1] | terminal[2])
    s3 = int(residual.sum())
    assert s3 == m-a-b-e == 2 + ((m-2)//2-a) + ((m-1)//2-b) - e
    assert {2, p-3} <= set(c[terminal[2]].tolist())
    good = c[residual & ~early_hit]
    sf = len(good)
    witness = int(good[0]) if sf else None
    records.append((p, m, a, b, e, s3, sf, witness))

    if p == 29 or sf == 0:
        # Independent coefficient-form computation of the polynomial gcds.
        F = Poly(X**m + 1, X, modulus=p)
        G = F
        assigned = {}
        values = []
        for j in [m-2, m-1, m, *range(m-2)]:
            v = [((-1)**k * comb(j,k) * comb(2*j-2*k,j) * pow(2,-j,p)) % p
                 for k in range(j//2 + 1)]
            Q = Poly.from_list(v, X, modulus=p)
            D = G.gcd(Q)
            if D.degree():
                assigned[j] = [int(z) for z in c if D.eval(int(z)) == 0]
                G = G.exquo(D)
            if witness is not None:
                values.append((j, int(Q.eval(witness)) % p))
        assert G.degree() == sf
        print("explicit", p, "disjoint roots by row", assigned,
              "final roots", good.tolist(), "witness Q values", sorted(values), flush=True)
    if sf == 0:
        break

print("columns: p,m,a_(m-2),a_(m-1),a_m,triple_survivors,all_survivors,least_witness")
print("first rows", records[:8])
print("last", records[-1], "number of primes", len(records))
for lo, hi in [(5,100), (100,1000), (1000,4000), (4000,8000), (8000,12001)]:
    group = [v for v in records if lo < v[0] < hi]
    if group:
        print("interval", lo, hi, "n", len(group),
              "total nonresidues, triple survivors, full survivors",
              tuple(sum(v[i] for v in group) for i in (1,5,6)),
              "maxima of individual terminal gcd degrees",
              tuple(max(v[i] for v in group) for i in (2,3,4)))
for i in (5,6):
    v = min(records, key=lambda v: Fraction(v[i], v[1]))
    print("minimum survivor fraction, column", i, Fraction(v[i],v[1]), "row", v)
```
