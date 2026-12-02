```python
from fractions import Fraction
from math import factorial
from sympy.utilities.iterables import partitions

fac = [factorial(i) for i in range(49)]
rows = []
minimizing_k = {}
witness9 = []

for n in [*range(10, 49, 2), *range(9, 49, 2)]:
    group_order = fac[n] // 2
    ks = range(2, (n - 1) // 2 + 1)
    D = [0] * (ks.stop)
    even_mass = 0

    for mult in partitions(n):
        if (n - sum(mult.values())) % 2:
            continue
        B, z = 1, 1
        for j, m in mult.items():
            z *= j**m * fac[m]
            for _ in range(m):
                B |= B << j
        size = fac[n] // z
        even_mass += size
        for k in ks:
            if not (B & (1 << k)):
                D[k] += size
        if n == 9 and not (B & 4):
            witness9.append((tuple(j for j, m in mult.items() for _ in range(m)), size))

    assert even_mass == group_order
    minimizing_k[n] = tuple(k for k in ks if D[k] == min(D[2:]))
    for k in ks:
        rows.append((n, k, D[k], group_order, Fraction(D[k], group_order),
                     325 * D[k] - 89 * group_order))

print("Columns: n, k, derangements, group order, delta, integer margin")
print("Pairs:", len(rows), "negative margins:", sum(r[5] < 0 for r in rows),
      "zero margins:", sum(r[5] == 0 for r in rows))
for label, pool in [("grid", rows), ("even n", [r for r in rows if r[0] % 2 == 0])]:
    least = min(r[4] for r in pool)
    print(label, "minimum delta:", [r for r in pool if r[4] == least])
print("Minimum integer margin:", min(rows, key=lambda r: r[5]))
for keys in sorted(set(minimizing_k.values())):
    print("Minimizing k:", keys, "at n:", sorted(n for n, v in minimizing_k.items() if v == keys))
print("A9 cycle types missing a 2-set, with counts:", witness9)
```
