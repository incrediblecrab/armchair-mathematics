```python
from collections import Counter
from math import gcd

def comps(d):
    return [(a, b, c, d-a-b-c)
            for a in range(d+1)
            for b in range(d-a+1)
            for c in range(d-a-b+1)]

def pencil(B):
    cols = {b: i for i, b in enumerate(comps(B))}
    rows = []
    for k in (1, 2):
        for a in comps(B-k):
            row = {}
            for j in range(4):
                b = list(a)
                b[j] += k
                row[cols[tuple(b)]] = j + 4*a[j]
            rows.append(row)
    return rows

def exact_pivots(rows, q):
    basis = {}
    selected = []
    for i, row in enumerate(rows):
        v = {c: 1 + q*s for c, s in row.items()}
        while v:
            c = min(v)
            if c not in basis:
                basis[c] = v
                selected.append((i, c))
                break
            w = basis[c]
            g = gcd(w[c], v[c])
            s, t = w[c]//g, v[c]//g
            v = {j: s*x for j, x in v.items()}
            for j, x in w.items():
                z = v.get(j, 0) - t*x
                if z:
                    v[j] = z
                else:
                    v.pop(j, None)
            if v:
                g = gcd(*v.values())
                if g > 1:
                    v = {j: x//g for j, x in v.items()}
    return selected

for B, classical_rank in [(5, 53), (6, 83)]:
    rows = pencil(B)
    t = classical_rank + 1
    counts = Counter()
    # Every t-by-t minor is in Z[q] of degree <= t.
    # Vanishing at all t+1 distinct integers certifies identical vanishing.
    for q in range(1, t+2):
        piv = exact_pivots(rows, q)
        counts[len(piv)] += 1
        if len(piv) >= t:
            from sympy import Matrix
            R = sorted(i for i, c in piv[:t])
            S = sorted(c for i, c in piv[:t])
            minor = Matrix([[1 + q*rows[i][c] if c in rows[i] else 0
                             for c in S] for i in R])
            d = int(minor.det(method="domain-ge"))
            assert d
            print("LOSS: B, q, size, determinant =", B, q, t, d)
            print("omit rows", sorted(set(range(len(rows)))-set(R)))
            print("omit cols", sorted(set(range(len(comps(B))))-set(S)))
            break
    else:
        print("B", B, "exact integer specializations 1 through", t+1,
              "rank histogram", dict(counts))
        print("formal rank", max(counts), "formal nullity", len(comps(B))-max(counts))
```
