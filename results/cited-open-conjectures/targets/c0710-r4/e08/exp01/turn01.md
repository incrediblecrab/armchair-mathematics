```python
from math import gcd, isqrt
from collections import Counter

def hits(a, q):
    out = []
    for i in range(55):
        t = a + i*q
        r = isqrt(t)
        if r*r == t:
            out.append((i, r))
    return out

V = 8192
print("benchmark (index, root):", hits(1, 24))
for d in (1, 2):
    # Include (2,53): reflection of (1,52) reverses the sign of q,
    # whereas this parametrization always runs from smaller to larger squares.
    records = {52: [], 53: []}
    tested = 0
    for v in range(2, V+1):
        vv = v*v
        for u in range(d*v//54 + 1, isqrt((d*vv-1)//54) + 1):
            if gcd(u, v) != 1:
                continue
            tested += 1
            X = d*vv - 54*u*u
            k = 54*u - d*v
            q = 4*u*v*(v-u)*k
            a = X*X
            for e in records:
                t = a + e*q
                r = isqrt(t)
                if r*r != t:
                    continue
                assert X > 0 and q > 0
                assert a+d*q == (X+2*u*k)**2 and a+54*q == (X+2*v*k)**2
                h = hits(a, q)
                records[e].append((len(h), u, v, X, q, h))
    for e, rows in records.items():
        rows.sort(key=lambda z: (-z[0], z[2], z[1]))
        print("d,e =", (d,e), "v <=", V, "coprime slopes tested =", tested,
              "fourth-anchor passes =", len(rows),
              "hit histogram =", sorted(Counter(z[0] for z in rows).items()))
        print("passing (u,v,hit count):", [(z[1],z[2],z[0]) for z in rows])
        if rows:
            print("best (count,u,v,X,q,index-root pairs):", rows[0])
        for z in rows:
            if z[0] >= 13:
                print("STRICT WIN:", z)
```
