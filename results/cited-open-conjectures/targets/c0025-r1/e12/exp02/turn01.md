```python
from fractions import Fraction as F
from math import gcd

N = 36
order = [1]
primary = [F(1)]
for m in range(1, N + 1):
    order.append(order[-1] * 2**(m - 1) * (2**m - (-1)**m))
    primary.append(F(2**(m * (m - 1)), order[m]))

# Column d records determinant w^d, where w generates F_4^*.
third = F(1, 3)
mass = [[F(1), F(0), F(0)]] + [[third] * 3 for _ in range(N)]
for e in range(3):
    # Solve A_e * new = (1 + t[w^e]/3) * mass in increasing degree.
    new = []
    for n in range(N + 1):
        row = []
        for d in range(3):
            rhs = mass[n][d]
            if n:
                rhs += third * mass[n - 1][(d - e) % 3]
            row.append(rhs - sum(primary[k] * new[n-k][(d-e*k) % 3]
                                 for k in range(1, n + 1)))
        new.append(row)
    mass = new

delta = {n: 3 * mass[n][0] for n in range(4, N + 1)}
target = F(89, 325)
for n in (6, 9, 12):
    print(f"n={n}: delta={delta[n]}")

for n, p in delta.items():
    psu_order = order[n] // (3 * gcd(n, 3))
    assert 0 <= p <= 1 and (p * psu_order).denominator == 1

best = min(delta.values())
print("minimum:", best, "at", [n for n, p in delta.items() if p == best])
print("margin above target:", best - target)
print("ranks below target:", [n for n, p in delta.items() if p < target])
print("n=4 derangements and group order:", delta[4] * (order[4] // 3), order[4] // 3)

tail = [delta[n] for n in range(18, N + 1)]
scale = 10**9
print("exact enclosure for n=18..36:",
      F((scale * min(tail)) // 1, scale), "<= delta <=",
      F(-((-scale * max(tail)) // 1), scale))
```
