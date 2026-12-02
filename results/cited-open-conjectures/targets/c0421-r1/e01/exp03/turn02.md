```python
from fractions import Fraction
import numpy as np
from sympy import primerange

# For the same three factors, distinguish total row hits from distinct hits.
# This tests whether the last class even has enough hits before removing repeats.
rows = []
for p in primerange(3, 8193):
    if p % 8 != 3:
        continue
    h, m = (p + 1)//4, (p - 1)//2
    u = np.arange(1, m + 1, dtype=np.int64)
    c = (-u*u) % p
    s = np.array([2*(v + 1)*pow(v - 1, -1, p) % p for v in c.tolist()],
                 dtype=np.int64)
    a, b = np.full_like(s, 2), s
    for bit in bin(h)[2:]:
        odd = (a*b - s) % p
        a, b = ((a*a - 2) % p, odd) if bit == "0" else (odd, (b*b - 2) % p)
    assert np.all((a == 2) | (a == p - 2) | (a == 0))
    labels = np.where(a == 2, 0, np.where(a == p - 2, 1, 2))

    hits = np.zeros_like(c)
    first = np.full_like(c, -1)
    a = b = np.ones_like(c)
    for r in range(1, m):
        a, b = b, ((2*r + 1)*(c if r % 2 else 1)*b - (r*r % p)*a) % p
        zero = b == 0
        hits += zero
        first[zero & (first == -1)] = r + 1
    masks = [labels == i for i in range(3)]
    N = tuple(int(mask.sum()) for mask in masks)
    I = tuple(int(hits[mask].sum()) for mask in masks)
    D = tuple(int(np.count_nonzero(hits[mask])) for mask in masks)
    assert N == ((h - 1)//2, (h - 1)//2, h)
    if sum(D) == m:
        print("COUNTEREXAMPLE:", p, sorted(zip(c.tolist(), first.tolist())))
        break
    rows.append((p, N, I, D))

print("Format: (p, candidates by class, total row hits by class, distinct hits by class)")
print("Primes tested with survivors:", len(rows))
for i in range(3):
    eligible = [row for row in rows if row[1][i]]
    worst = max(eligible, key=lambda row: Fraction(row[2][i], row[1][i]))
    enough = [row[0] for row in eligible if row[2][i] >= row[1][i]]
    print("class", i, "maximum total hits/capacity:",
          Fraction(worst[2][i], worst[1][i]), worst)
    print("class", i, "primes with total hits >= capacity:", enough)
    print("class", i, "pooled capacity, total hits, distinct hits:",
          tuple(sum(row[k][i] for row in rows) for k in (1, 2, 3)))

worst = max(rows, key=lambda row: Fraction(sum(row[2]), sum(row[1])))
print("maximum global total hits/capacity:",
      Fraction(sum(worst[2]), sum(worst[1])), worst)
print("global budget sufficient but class 2 budget insufficient:",
      [p for p, N, I, D in rows if sum(I) >= sum(N) and I[2] < N[2]])
for row in rows:
    if row[0] in (11, 139, 1523, 8179):
        print("profile:", row)
```
