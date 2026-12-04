```python
from fractions import Fraction
from time import monotonic
import numpy as np
from sympy import primerange, isprime

start = monotonic()
rows = []
for ell in primerange(3, 16385):
    p = 2*ell - 1
    if not isprime(p):
        continue
    if monotonic() - start > 240:
        print("Time cutoff before eligible prime", p)
        break
    m = ell - 1
    k = m // 2
    squares = np.zeros(p, dtype=bool)
    z = np.arange(m+1, dtype=np.int64)
    squares[z*z % p] = True
    c = np.flatnonzero(~squares).astype(np.int64)
    # s+2 = 4c/(c-1), so chi(s+2)=+1 iff c-1 is a nonsquare.
    E = ~squares[c-1]
    assert len(c) == m and np.count_nonzero(E) == k

    # f_r = r! Q_r(c); r! is a unit at every rank tested.
    a = np.ones(m, dtype=np.int64)
    b = a.copy()
    hits = np.zeros(m, dtype=np.int32)
    for r in range(2, m+1):
        lead = (2*r-1)*b
        if not (r & 1):
            lead *= c
        a, b = b, (lead - ((r-1)**2 % p)*a) % p
        hits += b == 0
    S = [int(np.count_nonzero((hits == 0) & mask)) for mask in (E, ~E)]
    I = [int(hits[mask].sum()) for mask in (E, ~E)]
    cs = [int(c[(hits == 0) & mask][0]) if n else None for mask, n in zip((E, ~E), S)]
    rows.append((p, k, *S, *I, *cs))
    if S == [0, 0]:
        table = []
        for v in map(int, c):
            a0 = b0 = 1
            for r in range(2, m+1):
                a0, b0 = b0, ((2*r-1)*(v if r%2 == 0 else 1)*b0 - (r-1)*a0)*pow(r,-1,p) % p
                if b0 == 0:
                    table.append((v,r))
                    break
        assert len(table) == m
        print("COUNTEREXAMPLE p, first-zero table", p, table)
        break

def witness(p, c):
    if c is None:
        return None
    m = (p-1)//2
    assert pow(c,m,p) == p-1
    a = b = w = 1
    for r in range(2,m+1):
        a,b = b, ((2*r-1)*(c if r%2 == 0 else 1)*b - (r-1)*a)*pow(r,-1,p) % p
        w = w*b % p
    assert w
    return c,w

print("row = p,k,S_ell,S_2ell,I_ell,I_2ell,least surviving c in each sector")
old = [v for v in rows if v[0] <= 16384]
assert len(old) == 156 and tuple(sum(v[j] for v in old) for j in range(1,6)) == (279382,167463,161545,142726,153136)
for low,high in [(0,16384),(16384,32768),(0,32768)]:
    group = [v for v in rows if low < v[0] <= high]
    if not group:
        continue
    print("band", (low,high), "tested", len(group), "last", group[-1][0],
          "sums k,S1,S2,I1,I2", tuple(sum(v[j] for v in group) for j in range(1,6)))
    print("incidences sufficient: order ell, order 2ell, both, total ignoring sectors:",
          tuple(sum(f(v) for v in group) for f in (
              lambda v:v[4]>=v[1], lambda v:v[5]>=v[1],
              lambda v:min(v[4:6])>=v[1], lambda v:v[4]+v[5]>=2*v[1])))
    best = min(group, key=lambda v:(Fraction(max(v[2:4]),v[1]),v[0]))
    closest_I = max(group, key=lambda v:Fraction(min(v[4:6]),v[1]))
    raw = min(group, key=lambda v:(max(v[2:4]),v[0]))
    print("minimum larger residual degree", 2*max(raw[2:4]), raw)
    print("minimum larger sector survivor fraction",Fraction(max(best[2:4]),best[1]), best)
    print("maximum weaker incidence fraction",Fraction(min(closest_I[4:6]),closest_I[1]), closest_I)
    print("empty sectors", [v for v in group if min(v[2:4])==0])
    for v in dict.fromkeys((best,group[-1])):
        print("products",v[0],[witness(v[0],x) for x in v[6:]])
print("elapsed", round(monotonic()-start,1))
```
