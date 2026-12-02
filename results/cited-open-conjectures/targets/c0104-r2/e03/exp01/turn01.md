```python
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod

R, T = 5, 13
I = tuple(range(R))
splits = [(m, u) for m in (12, 13) for u in range(m // 2 + 1)]

def entry(n):
    p = {(0, 0): 1}
    for h in range(1, n):
        q = p.copy()
        for (u, v), c in p.items():
            if u + v < T:
                q[u+1, v] = q.get((u+1, v), 0) + h*c
                q[u, v+1] = q.get((u, v+1), 0) + (n-h)*c
        p = q
    return sorted((u+v, u, v, c) for (u, v), c in p.items())

Q = [entry(n) for n in range(15)]

@cache
def minor(J):
    if not J:
        return {(0, 0): 1}
    i = len(J) - 1
    out = {}
    for k, j in enumerate(J):
        sign = (-1)**(i+k)
        for (u, v), c in minor(J[:k] + J[k+1:]).items():
            c *= sign
            for d, s, t, z in Q[i+j]:
                if d > T-u-v:
                    break
                key = (u+s, v+t)
                out[key] = out.get(key, 0) + c*z
    return {key: c for key, c in out.items() if c}

F, raw_min = {}, {}
for J in combinations(range(11), R):
    g = (J[0],) + tuple(y-x-1 for x, y in zip(J, J[1:]))
    V = prod(y-x for x, y in combinations(J, 2))
    H = minor(J)
    values = []
    for m, u in splits:
        c = H.get((u, m-u), 0)
        assert c == H.get((m-u, u), 0)
        values.append(Fraction(c, V))
        record = (c, J, 10+sum(J)-m, u, m-u)
        if m not in raw_min or record < raw_min[m]:
            raw_min[m] = record
    F[g] = values
assert len(F) == 462 and max(map(sum, F)) == 6

diff = {}
for alpha in F:
    row = [Fraction(0) for _ in splits]
    for beta in product(*(range(k+1) for k in alpha)):
        w = (-1)**(sum(alpha)-sum(beta)) * prod(comb(k, j) for k, j in zip(alpha, beta))
        for t, f in enumerate(F[beta]):
            row[t] += w*f
    diff[alpha] = row

for m in (12, 13):
    degree = 2*m-20
    ix = [t for t, (layer, u) in enumerate(splits) if layer == m]
    print("m =", m, "raw minimum (coefficient, J, x-power, a-power, b-power):", raw_min[m])
    print("normalized origin, ascending a-power:", ", ".join(str(F[(0,)*R][t]) for t in ix))
    for k in range(7):
        records = [(row[t], alpha, splits[t][1])
                   for alpha, row in diff.items() if sum(alpha) == k for t in ix]
        lo, hi = min(records), max(records)
        print("order", k, "negative/zero/positive",
              tuple(sum((z < 0, z == 0, z > 0)[s] for z, _, _ in records) for s in range(3)),
              "min", str(lo[0]), "at", (lo[1], lo[2]), "max", str(hi[0]))
    for t in ix:
        z, alpha = min((row[t], alpha) for alpha, row in diff.items() if sum(alpha) <= degree)
        print("u", splits[t][1], "minimum in degree bound", str(z), "at", alpha)
    neg = sorted((z, alpha, splits[t][1]) for alpha, row in diff.items()
                 if sum(alpha) <= degree for t in ix if (z := row[t]) < 0)
    if neg:
        print("most negative differences:", [(str(z), alpha, u) for z, alpha, u in neg[:10]])
```
