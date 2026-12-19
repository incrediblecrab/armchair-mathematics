```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial

# Each addable box sends f(shape) to one successor. Thus each successor
# receives the sum over its removable-corner predecessors.
P = [[1]]
level = {(): 1}
for s in range(1, 47):
    nxt = defaultdict(int)
    for shape, f in level.items():
        nxt[shape + (1,)] += f
        for i, width in enumerate(shape):
            if i == 0 or shape[i - 1] > width:
                nxt[shape[:i] + (width + 1,) + shape[i + 1:]] += f
    level = nxt
    row = [0] * (s + 1)
    for shape, f in level.items():
        row[shape[0]] += f * f
    assert sum(row) == factorial(s) and row[1] == row[s] == 1
    P.append(row)
del level, nxt

def product(a, b):
    c = [0] * (a + b + 1)
    for i in range(1, a + 1):
        for j in range(1, b + 1):
            c[i + j] += P[a][i] * P[b][j]
    return c

signs = Counter()
ties = Counter()
first_negative = None
bulk = {gap: [] for gap in (0, 1, 2)}
for n in range(18, 46):
    for gap in bulk:
        m = n - gap
        left = product(m - 1, n + 1)
        right = product(m, n)
        peak = max(right)
        modes = tuple(d for d, r in enumerate(right) if r == peak)
        candidates = []
        for d in range(2, m + n + 1):
            l, r = left[d], right[d]
            sign = (l > r) - (l < r)
            signs[sign] += 1
            if sign < 0 and first_negative is None:
                first_negative = (m, n, d, l, r)
            if sign == 0:
                ties["bottom" if d == 2 else "top" if d == m+n else "interior"] += 1
            if d != m + n and any(abs(d - h) <= 4 for h in modes):
                candidates.append((Fraction(l, r), m, n, d, modes, l, r))
        bulk[gap].append(min(candidates))

print("Pairs:", sum(map(len, bulk.values())), "supported degree checks:", sum(signs.values()))
print("Negative, equal, positive:", signs[-1], signs[0], signs[1], "ties:", dict(ties))
print("First negative (m,n,d,left,right):", first_negative)
ratio, m, n, d, modes, l, r = min(min(records) for records in bulk.values())
print("Global minimum within four degrees of a right mode:")
print("m,n,d =", m, n, d, "right modes =", modes)
print("left =", l, "\nright =", r, "\nleft/right =", ratio, "~", float(ratio))
for gap, records in bulk.items():
    print("n-m =", gap, "bulk minima at n=18,30,45:",
          [(v[2], v[3], float(v[0])) for v in records if v[2] in (18, 30, 45)],
          "strict decreases across 27 steps:",
          sum(b[0] < a[0] for a, b in zip(records, records[1:])))
```
