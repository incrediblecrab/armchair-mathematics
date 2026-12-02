```python
from fractions import Fraction
from math import comb, factorial

N = 292
fact = [factorial(n) for n in range(N + 1)]
division_weights = []
toda_weights = []
for n in range(N + 1):
    b = [comb(n, i) for i in range(n + 1)]
    division_weights.append([v * v for v in b[:-1]])
    toda_weights.append([
        (b[i] - (b[i - 1] if i else 0)) ** 2
        for i in range(n // 2 + 1)
    ])

# prev[n], cur[n] are (n!)^2 times the coefficients of F_{k-1}, F_k.
prev = [1] + [0] * N
cur = [1] * (N + 1)
rows = {s: [0, 1] for s in range(143, 147)}
for k in range(1, 146):
    nxt = fact[:k + 2]  # Every permutation of size n <= k+1 is counted.
    for n in range(len(nxt), len(cur) - 1):
        # Pair i and n+1-i on the right of Toda; the middle term is zero.
        rhs = sum(w * cur[i] * cur[n + 1 - i]
                  for i, w in enumerate(toda_weights[n]))
        # Isolate nxt[n] using prev[0] = 1.
        known = sum(w * nxt[i] * prev[n - i]
                    for i, w in enumerate(division_weights[n]))
        nxt.append(rhs - known)
    for s, row in rows.items():
        row.append(nxt[s] - cur[s])
    prev, cur = cur, nxt

for s, row in rows.items():
    assert sum(row) == fact[s]
    assert all(v > 0 for v in row[1:s + 1]) and not any(row[s + 1:])
print("Row sums equal s! for s =", *rows)

def coeff(s, t, d):
    return sum(rows[s][i] * rows[t][d - i]
               for i in range(max(1, d - t), min(s, d - 1) + 1))

ab = {d: (coeff(143, 146, d), coeff(144, 145, d))
      for d in range(54, 273)}
a, b = ab[54]
assert 1013 * b < 1000 * a < 1014 * b
print("d=54: 1013/1000 < A/B < 1014/1000")

gap = range(55, 273)
ratios = {d: Fraction(*ab[d]) for d in ab}
minimum = min(ratios[d] for d in gap)
neg = [d for d in gap if ratios[d] < 1]
print("Gap degrees:", len(gap), "negative:", len(neg),
      "zero differences:", sum(ratios[d] == 1 for d in gap))
print("Steps from d-1 to d, d=55..272:",
      "decreases", sum(ratios[d] < ratios[d - 1] for d in gap),
      "ties", sum(ratios[d] == ratios[d - 1] for d in gap),
      "increases", sum(ratios[d] > ratios[d - 1] for d in gap))
print("Minimizing degrees:", [d for d in gap if ratios[d] == minimum])
print("Exact minimum A/B:", minimum)
if neg:
    d = neg[0]
    a, b = ab[d]
    print("(m,n,d) =", (144, 145, d))
    print("A =", a)
    print("B =", b)
    print("A-B =", a - b)
```
